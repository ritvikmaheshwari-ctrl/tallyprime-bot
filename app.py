from __future__ import annotations

import csv
from concurrent.futures import ThreadPoolExecutor
import copy
import hashlib
import html
import json
import os
import re
import shutil
import subprocess
import tempfile
import uuid
import zipfile
import xml.etree.ElementTree as ET
from dataclasses import asdict, dataclass, field
from datetime import datetime
from decimal import Decimal, InvalidOperation
from difflib import SequenceMatcher
import socket
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from typing import Iterable
from urllib.parse import parse_qs, urlencode, urlparse

import pandas as pd
from PIL import Image, ImageEnhance, ImageFilter, ImageOps
from pdf2image import convert_from_path
from pypdf import PdfReader


BASE_DIR = Path(__file__).resolve().parent
RUNS_DIR = BASE_DIR / "runs"
UPLOADS_DIR = BASE_DIR / "uploads"
CLEANUP_DIR = BASE_DIR / "cleanup"
TMP_DIR = BASE_DIR / "tmp"
LATEST_EXPORT_DIR = BASE_DIR / "latest_export"
RUNS_DIR.mkdir(exist_ok=True)
UPLOADS_DIR.mkdir(exist_ok=True)
CLEANUP_DIR.mkdir(exist_ok=True)
TMP_DIR.mkdir(exist_ok=True)
LATEST_EXPORT_DIR.mkdir(exist_ok=True)

HOST = "127.0.0.1"
PORT = 8765
DEFAULT_BANK_LEDGER = "Bank"
DEFAULT_SUSPENSE_LEDGER = "Suspense"
DEFAULT_SUSPENSE_GROUP = "Suspense A/c"
MATCH_BANK_STATEMENT_COLUMNS = False
ACTIVE_FILES: dict[str, dict] = {}
LAST_RUN_DIR: Path | None = None
BILL_FILES: dict[str, dict] = {}
BILL_LAST_RUN_DIR: Path | None = None
CASH_FILES: dict[str, dict] = {}
CASH_LAST_RUN_DIR: Path | None = None
CASH_RECEIPT_RUN_DIR: Path | None = None
XML_EDITOR_STATE: dict[str, object] = {}
BANK_LEDGER_NAME = DEFAULT_BANK_LEDGER
EASYOCR_READER = None
DATE_PARSE_MODE = "auto"

GST_STATE_NAMES = {
    "01": "Jammu & Kashmir",
    "02": "Himachal Pradesh",
    "03": "Punjab",
    "04": "Chandigarh",
    "05": "Uttarakhand",
    "06": "Haryana",
    "07": "Delhi",
    "08": "Rajasthan",
    "09": "Uttar Pradesh",
    "10": "Bihar",
    "11": "Sikkim",
    "12": "Arunachal Pradesh",
    "13": "Nagaland",
    "14": "Manipur",
    "15": "Mizoram",
    "16": "Tripura",
    "17": "Meghalaya",
    "18": "Assam",
    "19": "West Bengal",
    "20": "Jharkhand",
    "21": "Odisha",
    "22": "Chhattisgarh",
    "23": "Madhya Pradesh",
    "24": "Gujarat",
    "26": "Dadra & Nagar Haveli and Daman & Diu",
    "27": "Maharashtra",
    "29": "Karnataka",
    "30": "Goa",
    "31": "Lakshadweep",
    "32": "Kerala",
    "33": "Tamil Nadu",
    "34": "Puducherry",
    "35": "Andaman & Nicobar Islands",
    "36": "Telangana",
    "37": "Andhra Pradesh",
    "38": "Ladakh",
    "97": "Other Territory",
    "99": "Other Country",
}


def stop_other_servers_on_port() -> None:
    current_pid = os.getpid()
    try:
        result = subprocess.run(
            ["netstat", "-ano"],
            capture_output=True,
            text=True,
            check=False,
            timeout=5,
        )
    except Exception:
        return
    pids: set[int] = set()
    for line in result.stdout.splitlines():
        if f":{PORT}" not in line or "LISTENING" not in line.upper():
            continue
        parts = line.split()
        if not parts:
            continue
        try:
            pid = int(parts[-1])
        except ValueError:
            continue
        if pid and pid != current_pid:
            pids.add(pid)
    for pid in pids:
        try:
            subprocess.run(["taskkill", "/PID", str(pid), "/F"], capture_output=True, check=False, timeout=5)
        except Exception:
            pass


def xml_text(value: object) -> str:
    return html.escape(str(value), quote=False)


def xml_attr(value: object) -> str:
    return html.escape(str(value), quote=False).replace('"', "&quot;")


def current_date_parse_mode() -> str:
    return DATE_PARSE_MODE


def set_date_parse_mode(mode: str) -> None:
    global DATE_PARSE_MODE
    clean = (mode or "auto").strip().lower()
    if clean not in {"auto", "dmy", "mdy", "ymd", "dym", "myd", "ydm"}:
        clean = "auto"
    DATE_PARSE_MODE = clean


def date_format_options(selected: str = "auto") -> str:
    options = [
        ("auto", "Auto detect"),
        ("dmy", "DD-MM-YYYY / DD/MM/YYYY"),
        ("mdy", "MM-DD-YYYY / MM/DD/YYYY"),
        ("ymd", "YYYY-MM-DD / YYYY/MM/DD"),
        ("dym", "DD-YYYY-MM / DD/YYYY/MM"),
        ("myd", "MM-YYYY-DD / MM/YYYY/DD"),
        ("ydm", "YYYY-DD-MM / YYYY/DD/MM"),
    ]
    return "".join(
        f'<option value="{value}"{" selected" if value == selected else ""}>{label}</option>'
        for value, label in options
    )


def date_format_placeholder(mode: str = "auto") -> str:
    clean = (mode or "auto").strip().lower()
    mapping = {
        "auto": "dd-mm-yyyy / mm-dd-yyyy / yyyy-mm-dd",
        "dmy": "dd-mm-yyyy",
        "mdy": "mm-dd-yyyy",
        "ymd": "yyyy-mm-dd",
        "dym": "dd-yyyy-mm",
        "myd": "mm-yyyy-dd",
        "ydm": "yyyy-dd-mm",
    }
    return mapping.get(clean, mapping["auto"])


@dataclass
class Entry:
    source_file: str
    source_kind: str
    voucher_type: str
    date: str
    party_ledger: str
    debit_ledger: str
    credit_ledger: str
    amount: float
    narration: str
    confidence: str
    needs_review: str
    cgst_amount: float = 0.0
    sgst_amount: float = 0.0
    igst_amount: float = 0.0
    total_amount: float = 0.0
    inventory_items: list[dict] = field(default_factory=list)
    charge_lines: list[dict] = field(default_factory=list)
    voucher_number: str = ""
    party_gstin: str = ""
    party_head: str = ""
    source_balance: float = 0.0


DATE_PATTERNS = [
    re.compile(r"\b(\d{1,2})[-/\.](\d{1,2})[-/\.](\d{2,4})\b"),
    re.compile(r"\b(\d{4})[-/\.](\d{1,2})[-/\.](\d{1,2})\b"),
]
MONTH_DATE_RE = re.compile(r"\b(\d{1,2})[-\s]([A-Za-z]{3,9})[-\s,](\d{2,4})\b", re.I)
AMOUNT_RE = re.compile(r"(?<!\w)(?:INR|Rs\.?|₹)?\s*([0-9]{1,3}(?:,[0-9]{2,3})*(?:\.[0-9]{1,2})?|[0-9]+(?:\.[0-9]{1,2})?)(?!\w)", re.I)
GSTIN_RE = re.compile(r"\b[0-9]{2}[A-Z]{5}[0-9]{4}[A-Z][1-9A-Z]Z[0-9A-Z]\b")
BANK_HEADER_RE = re.compile(
    r"transaction\s+date|value\s+date|description/narration|withdrawal|deposit|debit|credit|"
    r"particulars|narration|closing\s+balance|opening\s+balance|account\s+statement",
    re.I,
)
BANK_TXN_START_RE = re.compile(r"^\s*\d{1,2}\s+[A-Za-z]{3,9}\s+\d{4}\s+\d{1,2}\s+[A-Za-z]{3,9}\s+\d{4}\s*$")
BANK_TXN_INLINE_RE = re.compile(r"\b\d{1,2}\s+[A-Za-z]{3,9}\s+\d{4}\s+\d{1,2}\s+[A-Za-z]{3,9}\s+\d{4}\b")
NUMBERED_TXN_START_RE = re.compile(r"^\s*(\d+)\s+(\d{1,2}\s+[A-Za-z]{3,9}\s+\d{4})\s+(.*)$")
GENERIC_DATE_RE = re.compile(
    r"\b(?:\d{1,2}[-/\.]\d{1,2}[-/\.]\d{2,4}|\d{4}[-/\.]\d{1,2}[-/\.]\d{1,2}|\d{1,2}\s+[A-Za-z]{3,9}\s+\d{2,4})\b"
)
GENERIC_TXN_START_RE = re.compile(
    r"^\s*(?:\d+\s+)?(?:\d{1,2}[-/\.]\d{1,2}[-/\.]\d{2,4}|\d{4}[-/\.]\d{1,2}[-/\.]\d{1,2}|\d{1,2}\s+[A-Za-z]{3,9}\s+\d{2,4})\b"
)
HDFC_TXN_START_RE = re.compile(r"^\s*(\d{2}/\d{2}/\d{2})")
HDFC_MONEY_RE = re.compile(r"(?<![\w/])(-?(?:\d{1,3}(?:,\d{2,3})+|\d+)\.\d{2})(?!\w)")
BANK_NON_AMOUNT_RE = re.compile(
    r"reference\s+no|customer|account\s+type|account\s+number|statement|opening\s+balance|closing\s+balance|"
    r"address|ifsc|nominee|website|email|call\s+us|write\s+to\s+us|follow\s+us|page\s+\d+|toll-free|reg\.",
    re.I,
)


def _normalize_year_part(value: str) -> int:
    year = int(value)
    if year < 100:
        year += 2000
    return year


def parse_numeric_date_by_mode(text: str, mode: str = "auto", month_first: bool = False) -> str:
    raw = str(text).strip()
    match = re.fullmatch(r"(\d{1,4})[-/\.](\d{1,4})[-/\.](\d{1,4})", raw)
    if not match:
        return ""
    a, b, c = match.groups()
    try:
        if mode == "dmy":
            day, month, year = int(a), int(b), _normalize_year_part(c)
        elif mode == "mdy":
            month, day, year = int(a), int(b), _normalize_year_part(c)
        elif mode == "ymd":
            year, month, day = _normalize_year_part(a), int(b), int(c)
        elif mode == "dym":
            day, year, month = int(a), _normalize_year_part(b), int(c)
        elif mode == "myd":
            month, year, day = int(a), _normalize_year_part(b), int(c)
        elif mode == "ydm":
            year, day, month = _normalize_year_part(a), int(b), int(c)
        else:
            if len(a) == 4:
                year, month, day = _normalize_year_part(a), int(b), int(c)
            elif len(c) == 4 or len(c) <= 2:
                year = _normalize_year_part(c)
                month = int(a) if month_first else int(b)
                day = int(b) if month_first else int(a)
            else:
                return ""
        return datetime(year, month, day).strftime("%Y%m%d")
    except ValueError:
        return ""


def normalize_date(value: object) -> str:
    if value is None:
        return ""
    if isinstance(value, datetime):
        return value.strftime("%Y%m%d")
    text = str(value).strip()
    if not text or text.lower() in {"nan", "nat"}:
        return ""
    eight_digit = re.fullmatch(r"(\d{4})(\d{2})(\d{2})", text)
    if eight_digit:
        try:
            return datetime(
                int(eight_digit.group(1)),
                int(eight_digit.group(2)),
                int(eight_digit.group(3)),
            ).strftime("%Y%m%d")
        except ValueError:
            return ""
    explicit_numeric = parse_numeric_date_by_mode(text, current_date_parse_mode())
    if explicit_numeric:
        return explicit_numeric
    iso_date = re.fullmatch(r"(\d{4})-(\d{2})-(\d{2})", text)
    if iso_date:
        try:
            return datetime(
                int(iso_date.group(1)),
                int(iso_date.group(2)),
                int(iso_date.group(3)),
            ).strftime("%Y%m%d")
        except ValueError:
            return ""
    mode = current_date_parse_mode()
    if mode == "ymd":
        parsed = pd.to_datetime(text, yearfirst=True, dayfirst=False, errors="coerce")
    elif mode in {"mdy", "myd"}:
        parsed = pd.to_datetime(text, dayfirst=False, errors="coerce")
    else:
        parsed = pd.to_datetime(text, dayfirst=True, errors="coerce")
    if not pd.isna(parsed):
        return parsed.strftime("%Y%m%d")
    return ""


def normalize_numeric_date_text(text: str, month_first: bool = False) -> str:
    explicit = parse_numeric_date_by_mode(str(text).strip(), current_date_parse_mode(), month_first=month_first)
    if explicit:
        return explicit
    return parse_numeric_date_by_mode(str(text).strip(), "auto", month_first=month_first) or normalize_date(text)


def extract_report_period(text: str) -> tuple[str, str]:
    compact = re.sub(r"\s+", " ", text)
    patterns = [
        r"(\d{1,2}[-/\.]\d{1,2}[-/\.]\d{2,4})\s*(?:to|-)\s*(\d{1,2}[-/\.]\d{1,2}[-/\.]\d{2,4})",
        r"(\d{1,2}\s+[A-Za-z]{3,9}\s+\d{2,4})\s*(?:to|-)\s*(\d{1,2}\s+[A-Za-z]{3,9}\s+\d{2,4})",
    ]
    for pattern in patterns:
        match = re.search(pattern, compact, re.I)
        if not match:
            continue
        start = normalize_date(match.group(1))
        end = normalize_date(match.group(2))
        if start and end:
            return start, end
    return "", ""


def date_in_period(date_text: str, period_start: str, period_end: str) -> bool:
    return bool(date_text and period_start and period_end and period_start <= date_text <= period_end)


def choose_month_first_dates(samples: list[tuple[int, int, str]], period_start: str = "", period_end: str = "") -> bool:
    mode = current_date_parse_mode()
    if mode == "mdy":
        return True
    if mode == "dmy":
        return False
    if not samples:
        return False
    if period_start and period_end:
        month_first_hits = 0
        day_first_hits = 0
        for first, second, year_text in samples:
            raw = f"{first}/{second}/{year_text}"
            month_first_hits += 1 if date_in_period(normalize_numeric_date_text(raw, month_first=True), period_start, period_end) else 0
            day_first_hits += 1 if date_in_period(normalize_numeric_date_text(raw, month_first=False), period_start, period_end) else 0
        if month_first_hits != day_first_hits:
            return month_first_hits > day_first_hits
    first_values = {part[0] for part in samples}
    second_values = {part[1] for part in samples}
    return len(first_values) <= 2 and len(second_values) > len(first_values)


def money(value: object) -> float:
    if value is None:
        return 0.0
    text = str(value).replace(",", "").replace("₹", "").replace("INR", "").replace("Rs.", "").strip()
    try:
        return round(abs(float(text)), 2)
    except ValueError:
        return 0.0


def first_date_in_text(text: str) -> str:
    for pattern in DATE_PATTERNS:
        match = pattern.search(text)
        if not match:
            continue
        groups = match.groups()
        if len(groups[0]) == 4:
            raw = f"{groups[2]}/{groups[1]}/{groups[0]}"
        else:
            raw = f"{groups[0]}/{groups[1]}/{groups[2]}"
        date = normalize_date(raw)
        if date:
            return date
    month_match = MONTH_DATE_RE.search(text)
    if month_match:
        date = normalize_date(" ".join(month_match.groups()))
        if date:
            return date
    return ""


def largest_amount_in_text(text: str) -> float:
    amounts = []
    for match in AMOUNT_RE.finditer(text):
        raw = match.group(1).replace(",", "")
        if len(raw.split(".", 1)[0]) > 10:
            continue
        amounts.append(money(match.group(1)))
    amounts = [a for a in amounts if a > 0]
    return max(amounts) if amounts else 0.0


def amounts_in_text(text: str) -> list[float]:
    values: list[float] = []
    for match in AMOUNT_RE.finditer(text):
        digits = re.sub(r"\D", "", match.group(1))
        if len(digits) > 10:
            continue
        value = money(match.group(1))
        if value > 0:
            values.append(value)
    return values


def labeled_amount(text: str, labels: Iterable[str]) -> float:
    compact_text = re.sub(r"(?i)total\\s*amount", "total amount", text)
    compact_text = re.sub(r"(?i)tax\\s*amount", "tax amount", compact_text)
    compact_text = re.sub(r"(?i)atter", "after", compact_text)
    for label in labels:
        pattern = re.compile(
            rf"{label}[^\d]{{0,30}}((?:\d{{1,3}}(?:,\d{{2,3}})+|\d+)(?:\.\d{{1,2}})?)",
            re.I,
        )
        matches = pattern.findall(compact_text)
        if matches:
            return ocr_money(matches[-1], label)
    return 0.0


def ocr_money(value: object, label: str = "") -> float:
    amount = money(value)
    text = str(value).replace(",", "").strip()
    digits = re.sub(r"\D", "", text)
    if "." not in text and len(digits) in {5, 6} and re.search(r"tax|gst|cgst|sgst|igst", label, re.I):
        return round(float(digits) / 100, 2)
    return amount


def tax_label_amount(text: str, label: str) -> float:
    values = [
        ocr_money(value, label)
        for value in re.findall(
            rf"\b{label}\b[^\d]{{0,25}}((?:\d{{1,3}}(?:,\d{{2,3}})+|\d+)(?:\.\d{{1,2}})?)",
            text,
            re.I,
        )
    ]
    values = [value for value in values if value > 0]
    return round(max(values), 2) if values else 0.0


def bill_summary_taxable_amount(text: str) -> float:
    match = re.search(
        r"(?im)^Total:\s*\n\s*((?:\d{1,3}(?:,\d{2,3})+|\d+)(?:\.\d{1,2})?)",
        text,
    )
    return money(match.group(1)) if match else 0.0


def clean_item_name(name: str) -> str:
    name = name.replace("’", "'").replace("‘", "'").replace("“", '"').replace("”", '"')
    name = re.sub(r"^\s*\d+\s+", "", name.strip())
    name = re.sub(r"\s+", " ", name)
    return name.strip(" -:|[]")[:120]


def parse_bill_inventory(text: str) -> tuple[list[dict], list[dict]]:
    lines = [line.strip(" []|") for line in text.splitlines() if line.strip(" []|")]
    items: list[dict] = []
    charges: list[dict] = []
    item_name_re = re.compile(r"^\d+\s*[|/]\s*(.+?)\s*$")
    hsn_re = re.compile(r"^\d{4,8}$")
    qty_re = re.compile(r"^(\d+(?:,\d+)*(?:\.\d+)?)\s*([A-Za-z]+)$")
    rate_re = re.compile(r"^\d+(?:,\d+)*(?:\.\d{1,2})?$")
    item_end_indexes: list[int] = []

    index = 0
    while index < len(lines):
        line = lines[index]
        name_match = item_name_re.match(line)
        if not name_match:
            index += 1
            continue
        name = clean_item_name(name_match.group(1))
        if not name or len(name) < 3:
            index += 1
            continue
        next_index = len(lines)
        for probe in range(index + 1, len(lines)):
            if item_name_re.match(lines[probe]) or re.search(r"loading|fright|freight|cgst|sgst|igst|total", lines[probe], re.I):
                next_index = probe
                break
        normal_window = lines[index + 1:min(next_index, index + 6)]
        split_window = lines[max(0, index - 4):index] + lines[index + 1:min(next_index, index + 4)]
        hsn = ""
        quantity = ""
        unit = ""
        rate = 0.0
        amount = 0.0

        def read_parts(parts: list[str]) -> tuple[str, str, str, float, float, int]:
            found_hsn = ""
            found_quantity = ""
            found_unit = ""
            found_rate = 0.0
            found_amount = 0.0
            numbers: list[tuple[int, float]] = []
            for pos, part in enumerate(parts):
                compact = part.replace(" ", "")
                if not found_hsn and hsn_re.fullmatch(compact):
                    found_hsn = compact
                    continue
                if hsn_re.fullmatch(compact):
                    continue
                if not found_quantity:
                    qty_match = qty_re.match(compact)
                    if qty_match:
                        found_quantity = qty_match.group(1).replace(",", "")
                        found_unit = qty_match.group(2)
                        continue
                if rate_re.fullmatch(part.replace(",", "")):
                    value = money(part)
                    if value:
                        numbers.append((pos, value))
            if len(numbers) >= 2:
                found_rate = numbers[-2][1]
                found_amount = numbers[-1][1]
            elif numbers:
                found_amount = numbers[-1][1]
            consumed = numbers[-1][0] + 1 if numbers else len(parts)
            return found_hsn, found_quantity, found_unit, found_rate, found_amount, consumed

        hsn, quantity, unit, rate, amount, consumed = read_parts(normal_window)
        if not (hsn and amount):
            hsn, quantity, unit, rate, amount, _split_consumed = read_parts(split_window)
            consumed = len(normal_window)
        if hsn and amount:
            item_end_indexes.append(min(next_index, index + 1 + consumed))
            items.append({
                "name": name,
                "hsn": hsn,
                "quantity": quantity,
                "unit": unit,
                "rate": rate,
                "amount": amount,
            })
            index += 1
        else:
            index += 1

    def add_charge(ledger: str, hsn: str, amount: float) -> None:
        if not ledger or not amount:
            return
        clean_ledger = normalize_charge_ledger(ledger)
        for charge in charges:
            if str(charge.get("ledger", "")).strip().lower() == clean_ledger.lower():
                charge["amount"] = amount
                if hsn and not charge.get("hsn"):
                    charge["hsn"] = hsn
                return
        charges.append({"ledger": clean_ledger, "hsn": hsn, "amount": amount})

    charge_start = max(item_end_indexes) if item_end_indexes else 0
    charge_end = len(lines)
    for probe in range(charge_start, len(lines)):
        if re.search(r"amount\s+chargeable|tax\s+amount|company|declaration|authorised|e-way|eway", lines[probe], re.I):
            charge_end = probe
            break

    for index, line in enumerate(lines[charge_start:charge_end], start=charge_start):
        lower = line.lower()
        if "loading" in lower and "cutting" in lower:
            amount = next((money(part) for part in lines[index + 1:index + 5] if money(part) and not hsn_re.fullmatch(part.replace(" ", ""))), 0.0)
            if amount:
                add_charge("Loading & Cutting Charges", "8428", amount)
        elif "fright" in lower or "freight" in lower:
            amount = next((money(part) for part in lines[index + 1:index + 5] if money(part) and not hsn_re.fullmatch(part.replace(" ", ""))), 0.0)
            if amount:
                add_charge("Freight", "9965", amount)
        elif re.search(r"r/?off|round\s*off|rioff|roff", lower):
            for part in lines[index + 1:index + 4]:
                raw = part.replace("(", "-").replace(")", "")
                amount = money(raw)
                if amount:
                    add_charge("Round Off", "", -amount if "-" in raw else amount)
                    break
        elif is_possible_charge_label(line):
            amount = 0.0
            hsn = ""
            for part in lines[index + 1:index + 5]:
                compact = part.replace(" ", "")
                if not hsn and hsn_re.fullmatch(compact):
                    hsn = compact
                    continue
                if money(part):
                    amount = money(part)
                    break
            if amount:
                if is_negative_charge_context(lines, index):
                    amount = -amount
                add_charge(line, hsn, amount)
    return items, charges


def normalize_charge_ledger(label: str) -> str:
    clean = re.sub(r"\([^)]*\)", "", label)
    clean = clean.replace("&amp;", "&")
    clean = re.sub(r"[^A-Za-z0-9&/ +.-]", " ", clean)
    clean = re.sub(r"\bFRIGHT\b", "Freight", clean, flags=re.I)
    clean = re.sub(r"\bR/?OFF\b|\bRIOFF\b|\bROFF\b", "Round Off", clean, flags=re.I)
    clean = re.sub(r"\s+", " ", clean).strip(" -:|")
    if re.search(r"round off", clean, re.I):
        return "Round Off"
    if re.search(r"freight", clean, re.I):
        return "Freight"
    if re.search(r"loading.*cutting|cutting.*loading", clean, re.I):
        return "Loading & Cutting Charges"
    return clean[:80] or "Other Charges"


def is_possible_charge_label(line: str) -> bool:
    lowered = line.lower()
    if len(line) < 3 or len(line) > 90:
        return False
    if re.search(r"cgst|sgst|igst|taxable|total|amount|quantity|rate|goods|services|description|hsn|sac|less|state|gstin|invoice|dated", lowered):
        return False
    if re.match(r"^\d+\s*[|/]", line):
        return False
    if AMOUNT_RE.fullmatch(line) or re.fullmatch(r"\d{4,8}", line.replace(" ", "")):
        return False
    return bool(re.search(r"[A-Za-z]", line))


def is_negative_charge_context(lines: list[str], index: int) -> bool:
    context = " ".join(lines[max(0, index - 3):index + 2]).lower()
    return "less" in context or "discount" in lines[index].lower()


def extract_bill_amounts(text: str) -> tuple[float, float, float, float, float]:
    total = labeled_amount(text, [
        "total\\s*amount\\s*after\\s*tax",
        "totl\\s*amount\\s*after\\s*tax",
        "d?totl\\s*amount\\s*after\\s*tax",
        "toal\\s*amount\\s*after\\s*tar",
        "grand\\s+total",
        "total\\s+amount",
        "net\\s+amount",
        "invoice\\s+value",
        "\\btotal\\b",
    ])
    if total and total < 100:
        total = 0.0
    if not total:
        after_tax_match = re.search(r"(?i)(?:totl|total|toal|dtotl)\s*amount\s*(?:after|ater)?\s*(?:tax|tar)?[^\d]{0,20}(\d{4,6})", text)
        if after_tax_match:
            total = money(after_tax_match.group(1))
    cgst = tax_label_amount(text, "CGST")
    sgst = tax_label_amount(text, "SGST")
    igst = tax_label_amount(text, "IGST")
    gst = round(cgst + sgst + igst, 2)
    if not gst:
        gst = labeled_amount(text, ["\\bGST\\b", "tax\\s+amount", "\\btax\\b"])
        if gst and not (cgst or sgst or igst):
            cgst = round(gst / 2, 2)
            sgst = round(gst / 2, 2)
    all_amounts = amounts_in_text(text)
    if not total and all_amounts:
        total = max(amount for amount in all_amounts if amount < 10000000) if any(amount < 10000000 for amount in all_amounts) else 0.0
    taxable = labeled_amount(text, ["taxable\\s+value", "basic\\s+amount", "sub\\s*total", "amount"])
    summary_taxable = bill_summary_taxable_amount(text)
    if summary_taxable:
        taxable = summary_taxable
    if not taxable and total and gst:
        taxable = round(total - gst, 2)
    if not taxable:
        taxable = total
    if (taxable == total or taxable < 100 or abs(total - (taxable + gst)) > 1) and total and gst and not summary_taxable:
        taxable = round(total - gst, 2)
    return taxable, cgst, sgst, igst, total or taxable


def guess_party_from_text(text: str, fallback: str) -> str:
    lines = [ln.strip() for ln in text.splitlines() if ln.strip()]
    for label in ("Supplier", "Vendor", "Bill From", "From", "Paid to", "Received from"):
        for line in lines:
            if label.lower() in line.lower() and ":" in line:
                return line.split(":", 1)[1].strip()[:80] or fallback
    for line in lines[:10]:
        if len(line) > 4 and not GSTIN_RE.search(line) and not AMOUNT_RE.search(line):
            return line[:80]
    return fallback


def current_bank_ledger() -> str:
    return BANK_LEDGER_NAME or DEFAULT_BANK_LEDGER


def set_bank_ledger_name(name: str) -> None:
    global BANK_LEDGER_NAME
    clean = name.strip()
    BANK_LEDGER_NAME = clean or DEFAULT_BANK_LEDGER


def classify_bank_row(row: dict, filename: str, bank_ledger: str | None = None) -> Entry:
    lower = {str(k).lower(): k for k in row.keys()}

    def pick(names: Iterable[str]) -> object:
        for name in names:
            for key_lower, original in lower.items():
                if name in key_lower:
                    return row.get(original)
        return ""

    date = normalize_date(pick(["date", "txn date", "value date"]))
    desc = str(pick(["description", "narration", "particular", "details", "remarks"])).strip()
    debit = money(pick(["withdrawal", "debit", "paid", "dr"]))
    credit = money(pick(["deposit", "credit", "received", "cr"]))
    amount_value = credit or debit or money(pick(["amount"]))
    raw_amount = str(pick(["amount"])).strip()
    direction = str(pick(["dr/cr", "cr/dr", "type", "transaction type", "debit/credit"])).lower()
    if not credit and not debit and raw_amount.startswith("-"):
        debit = amount_value
    if not credit and not debit and amount_value:
        if "cr" in direction or "credit" in direction or "deposit" in direction:
            credit = amount_value
        elif "dr" in direction or "debit" in direction or "withdraw" in direction:
            debit = amount_value
    voucher_type = "Receipt" if credit and not debit else "Payment"
    party = desc[:80] or "Unknown Party"
    needs_review = "No" if date and amount_value and desc else "Yes"
    confidence = "Medium" if needs_review == "No" else "Low"
    return Entry(
        source_file=filename,
        source_kind="Bank Statement",
        voucher_type=voucher_type,
        date=date,
        party_ledger=DEFAULT_SUSPENSE_LEDGER,
        debit_ledger=(bank_ledger or current_bank_ledger()) if voucher_type == "Receipt" else DEFAULT_SUSPENSE_LEDGER,
        credit_ledger=DEFAULT_SUSPENSE_LEDGER if voucher_type == "Receipt" else (bank_ledger or current_bank_ledger()),
        amount=amount_value,
        narration=desc or f"Imported from {filename}",
        confidence=confidence,
        needs_review=needs_review,
    )


def is_bank_statement_text(text: str) -> bool:
    lower = text.lower()
    has_bank_words = len(BANK_HEADER_RE.findall(text)) >= 2 and "balance" in lower
    has_transaction_shape = len(GENERIC_TXN_START_RE.findall(text)) >= 3 and bool(re.search(r"\b(debit|credit|withdrawal|deposit|dr\.?|cr\.?)\b", lower))
    return has_bank_words or has_transaction_shape


def infer_bank_ledger_name(text: str) -> str:
    lines = [line.strip() for line in text.splitlines() if line.strip()]
    for line in lines:
        if line.lower().startswith("au current account"):
            return line
    for idx, line in enumerate(lines):
        if line.lower() == "account type" and idx + 1 < len(lines):
            candidate = lines[idx + 1].strip()
            if candidate and not candidate.startswith(":") and "propert" not in candidate.lower():
                return candidate
    if "bank of baroda" in text.lower() or "barb0" in text.lower():
        return "Bank of Baroda"
    if "icici" in text.lower() or "icic0" in text.lower():
        return "ICICI Bank"
    if "aubank.in" in text.lower() or "au current account" in text.lower():
        return "AU Bank"
    return DEFAULT_BANK_LEDGER


def parse_bank_amount_columns(line: str) -> tuple[float, float, float]:
    if BANK_NON_AMOUNT_RE.search(line):
        return 0.0, 0.0, 0.0
    normalized = line.replace("\u00a0", " ").replace("₹", " ")
    amount_token = r"(?:\d{1,3}(?:,\d{2,3})+|\d+)(?:\.\d{1,2})?"
    column_matches = re.findall(rf"(?<![\w])(-|{amount_token})(?![\w])", normalized)
    money_tokens = [token for token in column_matches if token == "-" or len(re.sub(r"\D", "", token)) <= 10]
    if len(money_tokens) < 3:
        return 0.0, 0.0, 0.0
    debit_token, credit_token, _balance_token = money_tokens[-3:]
    debit = 0.0 if debit_token == "-" else money(debit_token)
    credit = 0.0 if credit_token == "-" else money(credit_token)
    balance = 0.0 if _balance_token == "-" else money(_balance_token)
    return debit, credit, balance


def parse_bank_amount_line(line: str) -> tuple[float, float]:
    debit, credit, _balance = parse_bank_amount_columns(line)
    return debit, credit


def parse_numbered_amount_columns(line: str, previous_balance: float = 0.0) -> tuple[float, float, float]:
    normalized = line.replace("\u00a0", " ")
    for marker in (" Account No.", " Account Statement ", " End of Statement", " Any discrepancy", " Account Summary "):
        if marker in normalized:
            normalized = normalized.split(marker, 1)[0]
    amount_token = r"(?:\d{1,3}(?:,\d{2,3})+|\d+)(?:\.\d{1,2})"
    amounts = re.findall(amount_token, normalized)
    amounts = [a for a in amounts if len(re.sub(r"\D", "", a)) <= 10]
    if len(amounts) < 2:
        return 0.0, 0.0, 0.0
    balance = money(amounts[-1])
    amount_value = money(amounts[-2])
    if previous_balance:
        if balance > previous_balance:
            return 0.0, amount_value, balance
        if balance < previous_balance:
            return amount_value, 0.0, balance
    elif balance == amount_value:
        return 0.0, amount_value, balance
    desc_part = normalized[: normalized.rfind(amounts[-2])].upper()
    if "RECD:" in desc_part or " DEPOSIT" in desc_part or "/CR/" in desc_part:
        return 0.0, amount_value, balance
    if "DIRECT DEBIT" in desc_part or "NACH" in desc_part or "/DR/" in desc_part or "-DR-" in desc_part:
        return amount_value, 0.0, balance
    previous_balance_hint = 0.0
    return amount_value, 0.0, balance if balance or previous_balance_hint else balance


def trim_statement_footer(text: str) -> str:
    cleaned = text
    for marker in (" SUNIL SINGH SOLANKI Account No.", " Account No.", " Account Statement ", " End of Statement", " Any discrepancy", " Account Summary "):
        if marker in cleaned:
            cleaned = cleaned.split(marker, 1)[0]
    return cleaned.strip()


def likely_money_tokens(text: str) -> list[str]:
    normalized = text.replace("\u00a0", " ").replace("â‚¹", " ").replace("₹", " ")
    amount_token = r"(?:\d{1,3}(?:,\d{2,3})+|\d+)(?:\.\d{1,2})?"
    tokens = re.findall(rf"(?<![\w])({amount_token})(?![\w])", normalized)
    clean_tokens: list[str] = []
    for token in tokens:
        digits = re.sub(r"\D", "", token)
        if len(digits) > 10:
            continue
        if "." not in token and "," not in token and len(digits) > 6:
            continue
        clean_tokens.append(token)
    return clean_tokens


def amount_from_balance_change(amount_value: float, balance: float, previous_balance: float, text: str) -> tuple[float, float]:
    upper = text.upper()
    if previous_balance:
        if balance > previous_balance:
            return 0.0, amount_value
        if balance < previous_balance:
            return amount_value, 0.0
    if re.search(r"\b(CR|CREDIT|DEPOSIT|RECEIVED|RECD)\b|/CR/", upper):
        return 0.0, amount_value
    if re.search(r"\b(DR|DEBIT|WITHDRAWAL|PAID|PAYMENT|SENT)\b|/DR/|-DR-", upper):
        return amount_value, 0.0
    return amount_value, 0.0


def balance_from_label(text: str, label: str) -> float:
    pattern = re.compile(rf"{label}[^0-9-]*((?:\d{{1,3}}(?:,\d{{2,3}})+|\d+)(?:\.\d{{1,2}})?)", re.I)
    matches = pattern.findall(text)
    return money(matches[-1]) if matches else 0.0


def parse_generic_bank_amounts(text: str, previous_balance: float = 0.0) -> tuple[float, float, float]:
    if BANK_NON_AMOUNT_RE.search(text):
        return 0.0, 0.0, 0.0
    tokens = likely_money_tokens(text)
    if not tokens:
        return 0.0, 0.0, 0.0
    upper = text.upper()
    if len(tokens) >= 3:
        debit = money(tokens[-3])
        credit = money(tokens[-2])
        balance = money(tokens[-1])
        if debit and credit:
            debit, credit = amount_from_balance_change(credit or debit, balance, previous_balance, text)
        return debit, credit, balance
    if len(tokens) == 2:
        amount_value = money(tokens[-2])
        balance = money(tokens[-1])
        debit, credit = amount_from_balance_change(amount_value, balance, previous_balance, text)
        return debit, credit, balance
    amount_value = money(tokens[-1])
    debit, credit = amount_from_balance_change(amount_value, 0.0, previous_balance, text)
    if re.search(r"\bBAL(?:ANCE)?\b", upper):
        return 0.0, 0.0, amount_value
    return debit, credit, 0.0


def clean_generic_narration(text: str) -> str:
    narration = GENERIC_DATE_RE.sub(" ", text, count=1)
    tokens = likely_money_tokens(narration)
    for token in reversed(tokens[-4:]):
        narration = re.sub(rf"\s*{re.escape(token)}\s*$", "", narration).strip()
    narration = re.sub(r"\s+", " ", narration).strip(" -|:")
    return trim_statement_footer(narration)[:220]


def parse_bob_bank_statement_text(path: Path, text: str, bank_ledger_override: str = "") -> tuple[list[Entry], dict] | None:
    compact = re.sub(r"\s+", " ", text.replace("\u00a0", " ")).strip()
    header = compact[:4000].lower()
    if "bank of baroda" not in header:
        return None
    if not all(word in header for word in ("withdrawals", "deposits", "balance", "particulars")):
        return None

    bank_ledger_name = bank_ledger_override.strip() or "Bank of Baroda"
    amount_re = re.compile(r"((?:\d{1,3}(?:,\d{2,3})+|\d+)(?:\.\d{1,2}))(?:\s*(Cr|Dr))?", re.I)
    date_re = re.compile(r"(\d{1,2}-\d{1,2}-\d{2})(?!\d)")
    entries: list[Entry] = []
    opening_balance = 0.0
    previous_balance = 0.0
    have_previous_balance = False
    closing_balance = 0.0
    transaction_headers = 0
    current_date = ""

    def signed_balance(token: str, suffix: str) -> float:
        value = money(token)
        return -value if suffix.strip().lower() == "dr" else value

    def clean_bob_narration(segment: str, token_positions: list[tuple[int, int]]) -> str:
        if token_positions:
            # The amount offsets belong to the original segment.  Cut the
            # amount columns before removing the date so the offsets stay
            # aligned and amount/balance fragments do not leak into narration.
            cutoff = token_positions[-2][0] if len(token_positions) >= 2 else token_positions[-1][0]
            body = segment[:cutoff]
        else:
            body = segment
        body = date_re.sub(" ", body, count=1)
        body = re.sub(r"\b(?:Page\s+\d+\s+of\s+\d+|Transaction\s+Details|BANK\s+OF\s+BARODA|Statement\s+of\s+account).*$", "", body, flags=re.I)
        body = re.sub(r"\s+", " ", body).strip(" -|:")
        return body[:500]

    def clean_bob_continuation(segment: str) -> str:
        body = re.sub(r"\s+", " ", segment.replace("\u00a0", " ")).strip()
        if not body or re.fullmatch(r"[-_=\s]+", body):
            return ""
        if re.search(
            r"(?:\b(?:Page Total|Statement of account|A/C Number|Account Open Date|"
            r"Transaction Details|BANK OF BARODA|DATE\s+PARTICULARS|"
            r"Unless the constituent|HELPLINE|BRANCH PHONE|MICR CODE|IFSC CODE)\b|Note\s*:)",
            body,
            re.I,
        ):
            return ""
        if re.search(r"https?://|tran_rpt\.jsp", body, re.I):
            return ""
        return body.strip(" -|:")[:500]

    def append_bob_continuation(segment: str) -> None:
        if not entries:
            return
        continuation = clean_bob_continuation(segment)
        if not continuation:
            return
        existing = entries[-1].narration.strip()
        if continuation.lower() in existing.lower():
            return
        existing_method = re.match(r"([A-Z]+)[/-]", existing, re.I)
        continuation_method = re.match(r"([A-Z]+)[/-]", continuation, re.I)
        if (
            existing_method
            and continuation_method
            and existing_method.group(1).upper() == continuation_method.group(1).upper()
        ):
            # BOB prints a short reference on the dated row and the complete
            # transaction detail on the following row.  Keep the complete row
            # instead of duplicating the abbreviated reference.
            entries[-1].narration = continuation[:500]
            return
        entries[-1].narration = f"{existing} | {continuation}".strip(" |")[0:500]

    def split_bob_line(line: str) -> list[str]:
        line = re.sub(r"\s+", " ", line.replace("\u00a0", " ")).strip()
        matches = list(date_re.finditer(line))
        if not matches:
            return [line] if line else []
        parts: list[str] = []
        prefix = line[: matches[0].start()].strip()
        if prefix:
            parts.append(prefix)
        for index, match in enumerate(matches):
            end = matches[index + 1].start() if index + 1 < len(matches) else len(line)
            part = line[match.start():end].strip()
            if part:
                parts.append(part)
        return parts

    for raw_line in text.splitlines():
        # On a PDF page break, Bank of Baroda may place the previous
        # transaction's second narration row after "Page No" on the same
        # extracted line as the next page header.  Preserve that suffix before
        # ignoring the header itself.
        page_continuation = re.search(
            r"Page\s+No\s*:\s*\d+\s+((?:UPI|NEFT|RTGS|IMPS|NACH|ECS|ACH|ATM|POS|ECOM|TRANSFER|TRF|CASH|CHEQUE|CHQ)[/-].*)$",
            re.sub(r"\s+", " ", raw_line.replace("\u00a0", " ")).strip(),
            re.I,
        )
        if page_continuation:
            append_bob_continuation(page_continuation.group(1))
        for segment in split_bob_line(raw_line):
            if re.search(r"\b(Page Total|Statement of account|A/C Number|Account Open Date|Note:|Transaction Details|BANK OF BARODA)\b", segment, re.I):
                continue
            date_match = date_re.search(segment)
            if not date_match:
                append_bob_continuation(segment)
                continue
            if date_match:
                parsed_date = normalize_numeric_date_text(date_match.group(1))
                if parsed_date:
                    current_date = parsed_date
                segment = segment[date_match.start():].strip()
            raw_date = current_date
            amount_matches = [
                item
                for item in amount_re.finditer(segment)
                if len(re.sub(r"\D", "", item.group(1))) <= 10
            ]
            if not amount_matches:
                continue
            if re.search(r"\bB/F\b", segment, re.I) and len(amount_matches) == 1:
                opening_balance = signed_balance(amount_matches[-1].group(1), amount_matches[-1].group(2) or "")
                previous_balance = opening_balance
                have_previous_balance = True
                closing_balance = opening_balance
                continue
            if len(amount_matches) < 2 or not raw_date:
                continue
            balance_match = amount_matches[-1]
            amount_match = amount_matches[-2]
            balance = signed_balance(balance_match.group(1), balance_match.group(2) or "")
            amount_value = money(amount_match.group(1))
            if not amount_value:
                continue
            debit = credit = 0.0
            if have_previous_balance:
                change = round(balance - previous_balance, 2)
                if change == 0:
                    previous_balance = balance
                    closing_balance = balance
                    continue
                if change and abs(abs(change) - amount_value) > 0.05:
                    amount_value = abs(change)
                if change > 0:
                    credit = amount_value
                elif change < 0:
                    debit = amount_value
            if not (debit or credit):
                upper = segment.upper()
                if re.search(r"\b(DEPOSIT|CREDIT|CR)\b|/CR/", upper):
                    credit = amount_value
                elif re.search(r"\b(WITHDRAWAL|DEBIT|CHARGES?|PAYMENT|DR)\b|/DR/", upper):
                    debit = amount_value
                else:
                    debit = amount_value
            voucher_type = "Receipt" if credit else "Payment"
            narration = clean_bob_narration(segment, [(item.start(), item.end()) for item in amount_matches])
            entries.append(Entry(
                source_file=path.name,
                source_kind="Bank Statement",
                voucher_type=voucher_type,
                date=raw_date,
                party_ledger=DEFAULT_SUSPENSE_LEDGER,
                debit_ledger=bank_ledger_name if voucher_type == "Receipt" else DEFAULT_SUSPENSE_LEDGER,
                credit_ledger=DEFAULT_SUSPENSE_LEDGER if voucher_type == "Receipt" else bank_ledger_name,
                amount=amount_value,
                narration=narration or f"Imported from {path.name}",
                confidence="Medium",
                needs_review="No",
            ))
            transaction_headers += 1
            previous_balance = balance
            have_previous_balance = True
            closing_balance = balance

    if not entries:
        return None
    return entries, {
        "file": path.name,
        "kind": "bob_bank_statement_text",
        "transaction_headers": transaction_headers,
        "transactions": len(entries),
        "opening_balance": opening_balance,
        "closing_balance": closing_balance,
        "bank_ledger_name": bank_ledger_name,
        "preview": text[:1000],
    }


def parse_generic_bank_statement_text(path: Path, text: str, bank_ledger_override: str = "") -> tuple[list[Entry], dict]:
    bank_ledger_name = bank_ledger_override.strip() or current_bank_ledger()
    lines = [line.strip() for line in text.splitlines() if line.strip()]
    blocks: list[list[str]] = []
    current: list[str] = []
    for line in lines:
        if GENERIC_TXN_START_RE.match(line) and likely_money_tokens(line) and not BANK_NON_AMOUNT_RE.search(line):
            if current:
                blocks.append(current)
            current = [line]
        elif current:
            if re.search(r"statement generated|end of statement|opening\s+balance|closing\s+balance|page\s+\d+", line, re.I):
                continue
            current.append(line)
    if current:
        blocks.append(current)

    opening_balance = balance_from_label(text, "opening\\s+balance")
    explicit_closing = balance_from_label(text, "closing\\s+balance")
    previous_balance = opening_balance
    closing_balance = opening_balance
    entries: list[Entry] = []

    for block in blocks:
        combined = " ".join(block)
        date_match = GENERIC_DATE_RE.search(combined)
        date = normalize_date(date_match.group(0)) if date_match else ""
        debit, credit, balance = parse_generic_bank_amounts(combined, previous_balance)
        if not (debit or credit):
            continue
        amount_value = credit or debit
        voucher_type = "Receipt" if credit else "Payment"
        narration = clean_generic_narration(combined) or f"Imported from {path.name}"
        entries.append(Entry(
            source_file=path.name,
            source_kind="Bank Statement",
            voucher_type=voucher_type,
            date=date,
            party_ledger=DEFAULT_SUSPENSE_LEDGER,
            debit_ledger=bank_ledger_name if voucher_type == "Receipt" else DEFAULT_SUSPENSE_LEDGER,
            credit_ledger=DEFAULT_SUSPENSE_LEDGER if voucher_type == "Receipt" else bank_ledger_name,
            amount=amount_value,
            narration=narration,
            confidence="Medium" if date and balance else "Low",
            needs_review="No" if date and amount_value else "Yes",
        ))
        if balance:
            previous_balance = balance
            closing_balance = balance

    return entries, {
        "file": path.name,
        "kind": "generic_bank_statement_text",
        "transaction_headers": len(blocks),
        "transactions": len(entries),
        "opening_balance": opening_balance,
        "closing_balance": explicit_closing or closing_balance,
        "bank_ledger_name": bank_ledger_name,
        "preview": text[:1000],
    }


def parse_hdfc_inline_ocr_bank_statement_text(
    path: Path,
    text: str,
    bank_ledger_override: str = "",
) -> tuple[list[Entry], dict] | None:
    """Parse the OCR pass that keeps each HDFC table row on one line."""
    if "HDFC BANK" not in text[:10000].upper() or "STATEMENT OF ACCOUNT" not in text[:10000].upper():
        return None
    date_line = re.compile(
        r"^\s*([0-9OoIl]{1,4}[/-][0-9OoIl]{1,5}(?:[/-][0-9OoIl]{2,4})?)\s*(?:\||\s{2,})"
    )
    footer = re.compile(
        r"statement summary|generated on|generated by|requesting branch|this is a computer generated|"
        r"hdfc bank limited|end of statement|account status|account type|from\s*:|to\s*:",
        re.I,
    )

    def parse_date(raw_value: str) -> str:
        cleaned = raw_value.translate(str.maketrans({"o": "0", "O": "0", "I": "1", "l": "1"}))
        parts = [part for part in re.split(r"[/-]", cleaned) if part]
        if len(parts) == 2 and len(parts[1]) in {4, 5}:
            parts = [parts[0], parts[1][:2], parts[1][-2:]]
        elif len(parts) == 2 and len(parts[0]) >= 3:
            parts = [parts[0][:-2], parts[0][-2:], parts[1]]
        return parse_numeric_date_by_mode("/".join(parts), "dmy") if len(parts) == 3 else ""

    parsed_rows: list[dict] = []
    current: dict | None = None
    line_candidates = 0
    for raw_line in text.splitlines():
        line = re.sub(r"\s+", " ", raw_line.strip())
        if not line or footer.search(line):
            if footer.search(line) and current:
                parsed_rows.append(current)
                current = None
            continue
        start = date_line.match(line)
        amounts = list(HDFC_MONEY_RE.finditer(line))
        if start and len(amounts) >= 2:
            line_candidates += 1
            if current:
                parsed_rows.append(current)
            amount_match, balance_match = amounts[-2:]
            date = parse_date(start.group(1))
            if not date:
                current = None
                continue
            current = {
                "date": date,
                "amount": round(abs(float(amount_match.group(1).replace(",", ""))), 2),
                "balance": round(float(balance_match.group(1).replace(",", "")), 2),
                "narration": line[start.end():amount_match.start()].strip(" |-"),
            }
        elif current and not HDFC_MONEY_RE.search(line) and not footer.search(line):
            current["narration"] = f"{current['narration']} {line}".strip()
    if current:
        parsed_rows.append(current)
    if line_candidates < 20 or len(parsed_rows) < max(10, int(line_candidates * 0.75)):
        return None

    bank_ledger_name = bank_ledger_override.strip() or "HDFC Bank"
    entries: list[Entry] = []
    previous_balance = float(parsed_rows[0]["balance"])
    first_amount = float(parsed_rows[0]["amount"])
    opening_balance = round(previous_balance - first_amount, 2)
    previous_balance = opening_balance
    for index, row in enumerate(parsed_rows):
        amount = float(row["amount"])
        balance = float(row["balance"])
        change = round(balance - previous_balance, 2)
        if abs(change) >= 0.01 and abs(abs(change) - amount) <= 0.10:
            voucher_type = "Receipt" if change > 0 else "Payment"
        else:
            voucher_type = "Receipt" if re.search(r"deposit|credit|receipt|neft cr", row["narration"], re.I) else "Payment"
        entries.append(Entry(
            source_file=path.name,
            source_kind="Bank Statement",
            voucher_type=voucher_type,
            date=row["date"],
            party_ledger=DEFAULT_SUSPENSE_LEDGER,
            debit_ledger=bank_ledger_name if voucher_type == "Receipt" else DEFAULT_SUSPENSE_LEDGER,
            credit_ledger=DEFAULT_SUSPENSE_LEDGER if voucher_type == "Receipt" else bank_ledger_name,
            amount=amount,
            narration=re.sub(r"\s+", " ", row["narration"]).strip(" -|")[:1000],
            confidence="Medium",
            needs_review="Yes",
            source_balance=balance,
        ))
        previous_balance = balance
    return entries, {
        "file": path.name,
        "kind": "hdfc_scanned_bank_statement_inline_ocr",
        "rows": len(entries),
        "ocr_rows_detected": len(entries),
        "opening_balance": opening_balance,
        "closing_balance": parsed_rows[-1]["balance"],
        "bank_ledger_name": bank_ledger_name,
        "needs_review": True,
    }


def parse_hdfc_ocr_bank_statement_text(
    path: Path,
    text: str,
    bank_ledger_override: str = "",
) -> tuple[list[Entry], dict] | None:
    """Parse the OCR form of HDFC's image-only statement export."""
    if "=== OCR PASS SEPARATOR ===" in text:
        results = [
            parse_hdfc_ocr_bank_statement_text(path, part, bank_ledger_override)
            for part in text.split("=== OCR PASS SEPARATOR ===")
        ]
        usable = [result for result in results if result]
        if not usable:
            return None
        if len(usable) == 1:
            return usable[0]
        primary_entries, primary_raw = usable[0]
        merged: list[Entry] = []

        def compact(value: str) -> str:
            return re.sub(r"[^a-z0-9]", "", value.lower())

        def date_quality(candidate: Entry) -> int:
            narration = candidate.narration or ""
            complete_dates = len(re.findall(r"\b\d{2}/\d{2}(?:[/ :]\d{2,4})\b", narration))
            compact_dates = len(re.findall(r"\b\d{3,4}/\d{2,5}\b", narration))
            two_digit_day_dates = len(re.findall(r"\b\d{2}/\d{4,5}\b", narration))
            one_digit_day_dates = len(re.findall(r"\b\d/\d{4,5}\b", narration))
            return complete_dates * 2 + compact_dates + two_digit_day_dates * 2 + one_digit_day_dates

        def balance_ocr_close(left: Entry, right: Entry) -> bool:
            if left.source_balance <= 0 or right.source_balance <= 0:
                return False
            left_digits = re.sub(r"\D", "", f"{left.source_balance:.2f}")
            right_digits = re.sub(r"\D", "", f"{right.source_balance:.2f}")
            return len(left_digits) >= 7 and len(right_digits) >= 7 and (
                left_digits in right_digits or right_digits in left_digits
            )

        def is_duplicate(candidate: Entry) -> int | None:
            for index, existing in enumerate(merged):
                if existing.date != candidate.date and not (
                    existing.source_balance > 0
                    and candidate.source_balance > 0
                    and abs(existing.source_balance - candidate.source_balance) <= 0.10
                ):
                    continue
                amount_close = abs(existing.amount - candidate.amount) <= max(20.0, abs(candidate.amount) * 0.005)
                balance_close = (
                    existing.source_balance > 0
                    and candidate.source_balance > 0
                    and abs(existing.source_balance - candidate.source_balance) <= 0.10
                )
                narration_close = SequenceMatcher(
                    None,
                    compact(existing.narration),
                    compact(candidate.narration),
                ).ratio() > 0.65
                existing_refs = [
                    value for value in re.findall(r"[a-z0-9]{8,}", compact(existing.narration))
                    if sum(character.isdigit() for character in value) >= 4 and any(character != "0" for character in value if character.isdigit())
                ]
                candidate_refs = [
                    value for value in re.findall(r"[a-z0-9]{8,}", compact(candidate.narration))
                    if sum(character.isdigit() for character in value) >= 4 and any(character != "0" for character in value if character.isdigit())
                ]
                reference_close = any(
                    left in right or right in left or SequenceMatcher(None, left, right).ratio() > 0.75
                    for left in existing_refs
                    for right in candidate_refs
                )
                if existing.date != candidate.date and not balance_close and not (
                    reference_close or balance_ocr_close(existing, candidate)
                ):
                    continue
                if balance_close or (
                    amount_close
                    and (
                        narration_close
                        or existing.date == candidate.date
                        or reference_close
                        or balance_ocr_close(existing, candidate)
                    )
                ):
                    return index
            return None

        base_candidates = sorted(
            usable[-1][0],
            key=date_quality,
            reverse=True,
        )
        for candidate in base_candidates:
            if candidate.amount <= 0:
                continue
            duplicate_index = is_duplicate(candidate)
            if duplicate_index is None:
                merged.append(candidate)
            elif date_quality(candidate) > date_quality(merged[duplicate_index]):
                merged[duplicate_index] = candidate

        # Use extra OCR passes only for recovery. If the source statement
        # exposes a count, stop at that source-derived target; otherwise keep
        # every candidate that is not a duplicate of the stable base.
        recovery_date_re = re.compile(
            r"[0-9OoIl]{1,2}[/-][0-9OoIl]{1,2}(?:[/-][0-9OoIl]{2,4}|[0-9OoIl]{2,4})"
        )

        def clean_recovery_candidate(candidate: Entry) -> bool:
            # A malformed OCR block can contain several complete transactions
            # and still have one final amount/balance pair. It must not be
            # counted as one voucher or used to satisfy the source total.
            date_tokens = recovery_date_re.findall(candidate.narration or "")
            if len(date_tokens) > 2:
                return False
            if re.search(r"statement\s+summary|generated\s+on|requesting\s+branch|hdfc\s+bank\s+limited", candidate.narration, re.I):
                return False
            period_start = str(primary_raw.get("statement_period_start", ""))
            period_end = str(primary_raw.get("statement_period_end", ""))
            if period_start and period_end and not period_start <= candidate.date <= period_end:
                return False
            if not re.fullmatch(r"\d{8}", candidate.date or ""):
                return False
            return True

        recovery_candidates: list[Entry] = []
        for entries, _raw in usable[:-1]:
            for candidate in entries:
                if candidate.amount <= 0 or not clean_recovery_candidate(candidate):
                    continue
                candidate_day = int(candidate.date[6:]) if len(candidate.date) == 8 else 0
                date_repaired = False
                if candidate_day <= 9 or candidate_day >= 20:
                    for index, existing in enumerate(merged):
                        existing_day = int(existing.date[6:]) if len(existing.date) == 8 else 0
                        if existing.date[:6] != candidate.date[:6]:
                            continue
                        if candidate_day <= 9 and existing_day < 20:
                            continue
                        if candidate_day >= 20 and existing_day > 9:
                            continue
                        if abs(existing.amount - candidate.amount) > max(20.0, abs(candidate.amount) * 0.005):
                            continue
                        same_transaction = (
                            SequenceMatcher(None, compact(existing.narration), compact(candidate.narration)).ratio() > 0.45
                            or balance_ocr_close(existing, candidate)
                        )
                        if same_transaction:
                            merged[index] = candidate
                            date_repaired = True
                            break
                if date_repaired:
                    continue
                duplicate_index = is_duplicate(candidate)
                if duplicate_index is not None:
                    if date_quality(candidate) > date_quality(merged[duplicate_index]):
                        merged[duplicate_index] = candidate
                    continue
                if recovery_candidates:
                    merged.extend(recovery_candidates)
                    pool_duplicate = is_duplicate(candidate)
                    del merged[-len(recovery_candidates):]
                    if pool_duplicate is not None:
                        continue
                recovery_candidates.append(candidate)
        expected_total = int(primary_raw.get("expected_transaction_count") or 0)
        if expected_total and len(merged) < expected_total:
            existing_balances = [entry.source_balance for entry in merged if entry.source_balance > 0]

            def recovery_score(candidate: Entry) -> tuple[int, int, str]:
                balance_links = sum(
                    1
                    for balance in existing_balances
                    if abs(abs(candidate.source_balance - balance) - candidate.amount) <= 0.10
                ) if candidate.source_balance > 0 else 0
                return balance_links, len(candidate.narration), candidate.date

            recovery_candidates.sort(key=recovery_score, reverse=True)
            needed = expected_total - len(merged)
            for candidate in recovery_candidates[:needed]:
                merged.append(candidate)
        else:
            merged.extend(recovery_candidates)
        all_entries = [candidate for entries, _raw in usable for candidate in entries]
        if primary_raw.get("padded_day_format"):
            repaired: list[Entry] = []
            for entry in merged:
                day = int(entry.date[6:]) if re.fullmatch(r"\d{8}", entry.date or "") else 0
                has_complete_date = bool(re.search(r"\b\d{2}[/-]\d{2}(?:[/-]\d{2,4}|\d{2,4})\b", entry.narration))
                replacement = None
                if day <= 9 and not has_complete_date:
                    candidates = [
                        candidate for candidate in all_entries
                        if candidate.amount > 0
                        and candidate.date[:6] == entry.date[:6]
                        and len(candidate.date) == 8
                        and int(candidate.date[6:]) >= 20
                        and abs(candidate.amount - entry.amount) <= max(20.0, entry.amount * 0.005)
                    ]
                    if candidates:
                        replacement = max(
                            candidates,
                            key=lambda candidate: SequenceMatcher(
                                None, compact(entry.narration), compact(candidate.narration)
                            ).ratio(),
                        )
                repaired.append(replacement or entry)
            merged = repaired
        merged.sort(key=lambda entry: entry.date)
        merged_raw = dict(primary_raw)
        merged_raw.update({
            "kind": "hdfc_scanned_bank_statement_multipass",
            "rows": len(merged),
            "ocr_pass_rows": [raw.get("rows", 0) for _entries, raw in usable],
            "ocr_deduplicated_rows": len(all_entries) - len(merged),
            "transaction_count_difference": (
                primary_raw.get("expected_transaction_count", 0) - len(merged)
                if primary_raw.get("expected_transaction_count")
                else 0
            ),
        })
        return merged, merged_raw
    header_text = text[:10000].upper()
    if "HDFC BANK" not in header_text or "STATEMENT OF ACCOUNT" not in header_text:
        return None

    inline_result = parse_hdfc_inline_ocr_bank_statement_text(path, text, bank_ledger_override)
    if inline_result:
        return inline_result

    def parse_ocr_row_date(raw_value: str) -> str:
        cleaned = raw_value.translate(str.maketrans({"o": "0", "O": "0", "I": "1", "l": "1"}))
        compact = re.sub(r"[^0-9]", "", cleaned)
        if len(compact) == 5:
            cleaned = f"{compact[0]}/{compact[1:3]}/{compact[3:]}"
        elif len(compact) == 6 and "/" not in cleaned and "-" not in cleaned:
            cleaned = f"{compact[:2]}/{compact[2:4]}/{compact[4:]}"
        parts = [part for part in re.split(r"[/-]", cleaned) if part]
        if len(parts) == 2 and len(parts[1]) in {4, 5}:
            parts = [parts[0], parts[1][:2], parts[1][-2:]]
        if len(parts) == 2 and len(parts[0]) >= 3:
            parts = [parts[0][:-2], parts[0][-2:], parts[1]]
        return parse_numeric_date_by_mode("/".join(parts), "dmy") if len(parts) == 3 else ""

    # OCR can mistake dates embedded in narration or balances for the row date.
    # Restrict accepted rows to the statement period when the header exposes it.
    period_date_re = r"[0-9OoIl]{1,2}[/-][0-9OoIl]{1,2}[/-][0-9OoIl]{2,4}"
    period_match = re.search(
        rf"\bfrom\s*[:\-]?\s*({period_date_re}).{{0,120}}?\bto\s*[:\-]?\s*({period_date_re})",
        text[:12000],
        re.I | re.S,
    )
    statement_period_start = ""
    statement_period_end = ""
    if period_match:
        for raw_period_date, target in zip(period_match.groups(), ("start", "end")):
            cleaned = raw_period_date.translate(str.maketrans({"o": "0", "O": "0", "I": "1", "l": "1"}))
            normalized = normalize_numeric_date_text(cleaned, month_first=False)
            if target == "start":
                statement_period_start = normalized
            else:
                statement_period_end = normalized

    summary_match = re.search(r"statement\s+summary(.*?)(?:generated\s+on|$)", text, re.I | re.S)
    summary_numbers = (
        re.findall(r"(?<![\d,])\d{1,3}(?:,\d{3})*(?:\.\d{2})?(?![\d,])", summary_match.group(1))
        if summary_match
        else []
    )
    summary_integer_counts = [value for value in summary_numbers if "." not in value]
    expected_dr_count = int(summary_integer_counts[0].replace(",", "")) if len(summary_integer_counts) >= 2 else 0
    expected_cr_count = int(summary_integer_counts[1].replace(",", "")) if len(summary_integer_counts) >= 2 else 0
    expected_transaction_count = expected_dr_count + expected_cr_count
    padded_day_format = len(re.findall(r"^\s*\d{2}[/-]", text, re.M)) >= 5

    blocks: list[list[str]] = []
    current: list[str] = []
    ocr_footer_boundary = re.compile(
        r"statement summary|generated on|generated by|requesting branch|this is a computer generated|"
        r"hdfc bank limited|end of statement",
        re.I,
    )
    ocr_date_line = re.compile(
        r"^\s*(?:[A-Za-z0-9]{1,5}/[A-Za-z0-9]{2,5}(?:/[A-Za-z0-9]{2,4})?|[0-9OoIl]{5,8})\b"
    )
    ocr_date_hint = ocr_date_line
    for raw_line in text.splitlines():
        line = re.sub(r"^[oO](?=\d)", "0", raw_line.strip())
        current_text = " ".join(current)
        if current and ocr_footer_boundary.search(line):
            blocks.append(current)
            current = []
        elif ocr_date_line.match(line) and current and re.search(r"\bfrom\b|statement of account", current_text, re.I) and not HDFC_MONEY_RE.search(current_text):
            current = [line]
        elif ocr_date_hint.search(line) and current and HDFC_MONEY_RE.search(current_text):
            if current:
                blocks.append(current)
            current = [line]
        elif ocr_date_line.match(line) and not current:
            current = [line]
        elif current:
            current.append(line)
    if current:
        blocks.append(current)

    parsed_rows: list[dict] = []
    footer_or_header = re.compile(
        r"statement of account|account branch|address|city|state|phone no|email|cust id|account no|"
        r"a/c open date|account status|joint holders|nomination|od limit|currency|hdfc bank|"
        r"withdrawal amt|deposit amt|closing balance|value dt|^page no|^from\s*:|^to\s*:|"
        r"opening balance|statement summary|generated on|this is a computer generated|registered office|"
        r"contents of this statement|please examine|end of statement",
        re.I,
    )
    for block_number, block in enumerate(blocks, start=1):
        start_match = ocr_date_line.match(block[0])
        amount_matches = list(HDFC_MONEY_RE.finditer(" ".join(block)))
        if not start_match or len(amount_matches) < 2:
            continue
        amount_match, balance_match = amount_matches[-2:]
        block_text = " ".join(block)
        row_prefix = block_text[:amount_match.start()]
        # The transaction date must be the first token on the transaction row.
        # Never search the full narration for a replacement date: that was the
        # source of dates that were not actually present as row dates.
        raw_row_date = start_match.group(0).strip()
        date = parse_ocr_row_date(raw_row_date)
        row_date_tokens = list(re.finditer(
            r"[0-9OoIl]{1,4}[/-][0-9OoIl]{1,4}(?:[/-][0-9OoIl]{2,4}|[0-9OoIl]{2,4})",
            row_prefix,
        ))
        valid_row_dates = [
            parse_ocr_row_date(match.group(0))
            for match in row_date_tokens
            if parse_ocr_row_date(match.group(0))
        ]
        if valid_row_dates:
            # The last date before the amount is HDFC's Value Dt column.
            date = valid_row_dates[-1]
        raw_day = re.split(r"[/-]", raw_row_date.translate(str.maketrans({"o": "0", "O": "0", "I": "1", "l": "1"})))[0]
        if padded_day_format and len(raw_day) == 1 and not any(
            len(re.split(r"[/-]", token.group(0))[0]) >= 2
            for token in row_date_tokens
        ):
            continue
        if date and len(raw_day) == 1 and len(row_date_tokens) > 1:
            # Tesseract can drop the leading digit of 21/22/.. on the first
            # date while preserving the complete value date on the same row.
            first_month_year = date[:6]
            for token_match in row_date_tokens[1:]:
                value_date = parse_ocr_row_date(token_match.group(0))
                if value_date and value_date[:6] == first_month_year and value_date[6:8] != date[6:8]:
                    date = value_date
                    break
        if not date or (
            statement_period_start
            and statement_period_end
            and not statement_period_start <= date <= statement_period_end
        ):
            # Some OCR layouts corrupt the first compact date but preserve the
            # value-date token later in the same row. Use only that row prefix,
            # never a date from a later transaction block.
            for date_match in re.finditer(
                r"[0-9OoIl]{1,4}[/-][0-9OoIl]{1,4}(?:[/-][0-9OoIl]{2,4}|[0-9OoIl]{2,4})",
                row_prefix,
            ):
                candidate_date = parse_ocr_row_date(date_match.group(0))
                if candidate_date and (
                    not statement_period_start
                    or not statement_period_end
                    or statement_period_start <= candidate_date <= statement_period_end
                ):
                    date = candidate_date
                    break
        if not date:
            continue
        if statement_period_start and statement_period_end and not (
            statement_period_start <= date <= statement_period_end
        ):
            continue
        amount_value = round(abs(float(amount_match.group(1).replace(",", ""))), 2)
        balance = round(float(balance_match.group(1).replace(",", "")), 2)
        # The OCR output may contain a second visual column after the amount
        # line. Everything before the first amount belongs to this narration;
        # text after it must never be attached to the voucher.
        narration = re.sub(
            r"\s+", " ", block_text[start_match.end():amount_match.start()]
        ).strip(" -|")[:1000]
        direction_text = narration.lower()
        parsed_rows.append({
            "date": date,
            "amount": amount_value,
            "balance": balance,
            "narration": narration,
            "first_direction": "Receipt" if re.search(r"deposit|credit|receipt|neft cr", direction_text) else "Payment",
        })
    if not parsed_rows:
        return None

    bank_ledger_name = bank_ledger_override.strip() or "HDFC Bank"
    entries: list[Entry] = []
    receipt_total = 0.0
    payment_total = 0.0
    first_balance = float(parsed_rows[0]["balance"])
    first_amount = float(parsed_rows[0]["amount"])
    first_type = str(parsed_rows[0]["first_direction"])
    opening_balance = round(first_balance - first_amount if first_type == "Receipt" else first_balance + first_amount, 2)
    previous_balance = opening_balance
    balance_mismatch_rows = 0
    for index, row in enumerate(parsed_rows):
        amount_value = float(row["amount"])
        balance = float(row["balance"])
        if index == 0:
            voucher_type = first_type
        else:
            change = round(balance - previous_balance, 2)
            if abs(change) >= 0.01 and abs(abs(change) - amount_value) <= 0.10:
                voucher_type = "Receipt" if change > 0 else "Payment"
            else:
                balance_mismatch_rows += 1
                direction_text = str(row["narration"]).lower()
                voucher_type = "Receipt" if re.search(r"deposit|credit|receipt|neft cr", direction_text) else "Payment"
        if voucher_type == "Receipt":
            receipt_total = round(receipt_total + amount_value, 2)
        else:
            payment_total = round(payment_total + amount_value, 2)
        entries.append(Entry(
            source_file=path.name,
            source_kind="Bank Statement",
            voucher_type=voucher_type,
            date=str(row["date"]),
            party_ledger=DEFAULT_SUSPENSE_LEDGER,
            debit_ledger=bank_ledger_name if voucher_type == "Receipt" else DEFAULT_SUSPENSE_LEDGER,
            credit_ledger=DEFAULT_SUSPENSE_LEDGER if voucher_type == "Receipt" else bank_ledger_name,
            amount=amount_value,
            narration=str(row["narration"]) or f"Imported from {path.name}",
            confidence="Medium",
            needs_review="Yes",
            source_balance=balance,
        ))
        previous_balance = balance
    if not entries:
        return None
    return entries, {
        "file": path.name,
        "kind": "hdfc_scanned_bank_statement",
        "rows": len(entries),
        "ocr_rows_detected": len(parsed_rows),
        "balance_mismatch_rows": balance_mismatch_rows,
        "statement_period_start": statement_period_start,
        "statement_period_end": statement_period_end,
        "expected_dr_count": expected_dr_count,
        "expected_cr_count": expected_cr_count,
        "expected_transaction_count": expected_transaction_count,
        "transaction_count_difference": expected_transaction_count - len(entries) if expected_transaction_count else 0,
        "padded_day_format": padded_day_format,
        "opening_balance": opening_balance,
        "closing_balance": parsed_rows[-1]["balance"],
        "bank_ledger_name": bank_ledger_name,
        "needs_review": True,
    }


def parse_hdfc_bank_statement_pdf(
    path: Path,
    text: str,
    bank_ledger_override: str = "",
) -> tuple[list[Entry], dict] | None:
    if path.suffix.lower() != ".pdf":
        return None
    header_text = text[:8000].upper()
    if "HDFC BANK" not in header_text:
        return None

    layout_text = extract_text_pdf_layout(path)
    layout_upper = layout_text.upper()
    required_headers = ("CHQ./REF.NO.", "WITHDRAWAL AMT.", "DEPOSIT AMT.", "CLOSING BALANCE")
    if not all(header in layout_upper for header in required_headers):
        return parse_hdfc_ocr_bank_statement_text(path, text, bank_ledger_override)

    header_line = next(
        (
            line
            for line in layout_text.splitlines()
            if "Withdrawal Amt." in line and "Deposit Amt." in line and "Closing Balance" in line
        ),
        "",
    )
    if not header_line:
        return None
    reference_column = header_line.index("Chq./Ref.No.")
    withdrawal_column_end = header_line.index("Withdrawal Amt.") + len("Withdrawal Amt.")
    deposit_column_start = header_line.index("Deposit Amt.")
    first_amount_boundary = (withdrawal_column_end + deposit_column_start) / 2

    blocks: list[list[str]] = []
    current: list[str] = []
    for line in layout_text.splitlines():
        if HDFC_TXN_START_RE.match(line):
            if current:
                blocks.append(current)
            current = [line]
        elif current:
            current.append(line)
    if current:
        blocks.append(current)

    footer_or_header = re.compile(
        r"statement of account|account branch|address|city|state|phone no|email|cust id|account no|"
        r"a/c open date|account status|joint holders|nomination|od limit|currency|hdfc bank|"
        r"withdrawal amt|deposit amt|closing balance|chq\./ref|value dt|^page no\.|^from\s*:|^to\s*:|"
        r"opening\s+balance|statement summary|generated on|this is a computer generated|registered office|"
        r"contents of this statement|please examine|end of statement",
        re.I,
    )

    parsed_rows: list[dict] = []
    for block_number, block in enumerate(blocks, start=1):
        start_match = HDFC_TXN_START_RE.match(block[0])
        amount_matches = list(HDFC_MONEY_RE.finditer(block[0]))
        if not start_match or len(amount_matches) != 2:
            raise ValueError(
                f"HDFC statement row {block_number} could not be read safely. "
                "The transaction line must contain one amount and one closing balance."
            )
        date = parse_numeric_date_by_mode(start_match.group(1), "dmy")
        if not date:
            raise ValueError(f"HDFC statement row {block_number} has an invalid date: {start_match.group(1)}")

        amount_match, balance_match = amount_matches
        amount_value = round(abs(float(amount_match.group(1).replace(",", ""))), 2)
        balance = round(float(balance_match.group(1).replace(",", "")), 2)
        first_narration = block[0][start_match.end():reference_column].strip()
        narration_lines = [first_narration] if first_narration else []
        for continuation in block[1:]:
            candidate = continuation[:reference_column].strip()
            if not candidate or footer_or_header.search(candidate) or re.fullmatch(r"[\d\s,./:-]+", candidate):
                continue
            narration_lines.append(candidate)
        narration = re.sub(r"\s+", " ", " ".join(narration_lines)).strip(" -|")[:1000]
        parsed_rows.append({
            "date": date,
            "amount": amount_value,
            "balance": balance,
            "narration": narration,
            "first_direction": "Payment" if amount_match.start() <= first_amount_boundary else "Receipt",
        })

    if not parsed_rows:
        return None

    bank_ledger_name = bank_ledger_override.strip() or "HDFC Bank"
    entries: list[Entry] = []
    receipt_total = 0.0
    payment_total = 0.0
    previous_balance = 0.0
    opening_balance = 0.0
    for index, row in enumerate(parsed_rows):
        amount_value = float(row["amount"])
        balance = float(row["balance"])
        if index == 0:
            voucher_type = str(row["first_direction"])
            opening_balance = round(
                balance + amount_value if voucher_type == "Payment" else balance - amount_value,
                2,
            )
            previous_balance = opening_balance
        else:
            change = round(balance - previous_balance, 2)
            if abs(change) < 0.01:
                raise ValueError(f"HDFC statement row {index + 1} has no running-balance movement.")
            voucher_type = "Receipt" if change > 0 else "Payment"
            if abs(abs(change) - amount_value) > 0.05:
                raise ValueError(
                    f"HDFC statement row {index + 1} on {row['date']} does not reconcile: "
                    f"transaction amount {amount_value:.2f}, balance movement {abs(change):.2f}."
                )

        expected_balance = round(
            previous_balance + amount_value if voucher_type == "Receipt" else previous_balance - amount_value,
            2,
        )
        if abs(expected_balance - balance) > 0.05:
            raise ValueError(
                f"HDFC statement row {index + 1} on {row['date']} failed balance validation: "
                f"expected {expected_balance:.2f}, found {balance:.2f}."
            )

        if voucher_type == "Receipt":
            receipt_total = round(receipt_total + amount_value, 2)
        else:
            payment_total = round(payment_total + amount_value, 2)
        narration = str(row["narration"]) or f"Imported from {path.name}"
        entries.append(Entry(
            source_file=path.name,
            source_kind="Bank Statement",
            voucher_type=voucher_type,
            date=str(row["date"]),
            party_ledger=DEFAULT_SUSPENSE_LEDGER,
            debit_ledger=bank_ledger_name if voucher_type == "Receipt" else DEFAULT_SUSPENSE_LEDGER,
            credit_ledger=DEFAULT_SUSPENSE_LEDGER if voucher_type == "Receipt" else bank_ledger_name,
            amount=amount_value,
            narration=narration,
            confidence="High",
            needs_review="No",
        ))
        previous_balance = balance

    closing_balance = float(parsed_rows[-1]["balance"])
    calculated_closing = round(opening_balance + receipt_total - payment_total, 2)
    if abs(calculated_closing - closing_balance) > 0.05:
        raise ValueError(
            "HDFC statement totals do not reconcile: "
            f"opening {opening_balance:.2f} + receipts {receipt_total:.2f} - payments {payment_total:.2f} "
            f"= {calculated_closing:.2f}, statement closing is {closing_balance:.2f}."
        )
    period_match = re.search(
        r"From\s*:\s*(\d{1,2}/\d{1,2}/\d{2,4})\s+To\s*:\s*(\d{1,2}/\d{1,2}/\d{2,4})",
        text,
        re.I,
    )
    if period_match:
        period_start = parse_numeric_date_by_mode(period_match.group(1), "dmy")
        period_end = parse_numeric_date_by_mode(period_match.group(2), "dmy")
    else:
        period_start, period_end = extract_report_period(text)
    return entries, {
        "file": path.name,
        "kind": "hdfc_bank_statement_layout",
        "transaction_headers": len(blocks),
        "transactions": len(entries),
        "opening_balance": opening_balance,
        "receipt_total": receipt_total,
        "payment_total": payment_total,
        "closing_balance": closing_balance,
        "calculated_closing_balance": calculated_closing,
        "reconciliation_difference": round(calculated_closing - closing_balance, 2),
        "period_start": period_start,
        "period_end": period_end,
        "bank_ledger_name": bank_ledger_name,
        "preview": layout_text[:1000],
    }


def parse_numbered_bank_statement_text(path: Path, text: str, bank_ledger_override: str = "") -> tuple[list[Entry], dict]:
    bank_ledger_name = bank_ledger_override.strip() or current_bank_ledger()
    lines = [line.strip() for line in text.splitlines() if line.strip()]
    opening_balance = 0.0
    for line in lines:
        if "Opening Balance" in line:
            amounts = re.findall(r"(?:\d{1,3}(?:,\d{2,3})+|\d+)(?:\.\d{1,2})", line)
            if amounts:
                opening_balance = money(amounts[-1])
                break

    blocks: list[list[str]] = []
    current: list[str] = []
    for line in lines:
        if NUMBERED_TXN_START_RE.match(line):
            if current:
                blocks.append(current)
            current = [line]
        elif current:
            if line.startswith("Statement Generated") or line.startswith("Savings Account Transactions") or line.startswith("# Date"):
                continue
            current.append(line)
    if current:
        blocks.append(current)

    entries: list[Entry] = []
    closing_balance = opening_balance
    previous_balance = opening_balance
    for block in blocks:
        combined = " ".join(block)
        match = NUMBERED_TXN_START_RE.match(block[0])
        if not match:
            continue
        date = normalize_date(match.group(2))
        debit, credit, balance = parse_numbered_amount_columns(combined, previous_balance)
        if not (debit or credit):
            continue
        if debit and credit:
            if balance > previous_balance:
                debit, credit = 0.0, credit or debit
            else:
                debit, credit = debit or credit, 0.0
        amount_value = credit or debit
        voucher_type = "Receipt" if credit else "Payment"
        narration = trim_statement_footer(re.sub(r"^\s*\d+\s+\d{1,2}\s+[A-Za-z]{3,9}\s+\d{4}\s+", "", combined))
        narration = re.sub(r"\s+(?:\d{1,3}(?:,\d{2,3})+|\d+)(?:\.\d{1,2})(?:\s+(?:\d{1,3}(?:,\d{2,3})+|\d+)(?:\.\d{1,2})){1,2}\s*$", "", narration).strip()[:220]
        entries.append(Entry(
            source_file=path.name,
            source_kind="Bank Statement",
            voucher_type=voucher_type,
            date=date,
            party_ledger=DEFAULT_SUSPENSE_LEDGER,
            debit_ledger=bank_ledger_name if voucher_type == "Receipt" else DEFAULT_SUSPENSE_LEDGER,
            credit_ledger=DEFAULT_SUSPENSE_LEDGER if voucher_type == "Receipt" else bank_ledger_name,
            amount=amount_value,
            narration=narration or f"Imported from {path.name}",
            confidence="Medium" if date else "Low",
            needs_review="No" if date else "Yes",
        ))
        previous_balance = balance or previous_balance
        closing_balance = previous_balance

    return entries, {
        "file": path.name,
        "kind": "numbered_bank_statement_text",
        "transaction_headers": len(blocks),
        "transactions": len(entries),
        "opening_balance": opening_balance,
        "closing_balance": closing_balance,
        "bank_ledger_name": bank_ledger_name,
        "preview": text[:1000],
    }


def split_inline_transaction_lines(lines: list[str]) -> list[str]:
    split_lines: list[str] = []
    for line in lines:
        matches = list(BANK_TXN_INLINE_RE.finditer(line))
        if not matches or BANK_TXN_START_RE.match(line):
            split_lines.append(line)
            continue
        cursor = 0
        for match in matches:
            prefix = line[cursor:match.start()].strip()
            if prefix:
                split_lines.append(prefix)
            split_lines.append(match.group(0))
            cursor = match.end()
        suffix = line[cursor:].strip()
        if suffix:
            split_lines.append(suffix)
    return split_lines


def parse_icici_bank_statement_text(path: Path, text: str, bank_ledger_override: str = "") -> tuple[list[Entry], dict] | None:
    header = text[:5000].lower()
    if "icici" not in header and "icic0" not in header:
        return None
    if not all(word in header for word in ("transaction", "available", "balance")):
        return None

    bank_ledger_name = bank_ledger_override.strip() or infer_bank_ledger_name(text)
    lines = [line.strip() for line in text.splitlines() if line.strip()]
    start_re = re.compile(r"^\s*(\d{1,5})\s+([A-Z]\d{3,})\s+(\d{1,2}-[A-Za-z]{3}-(?:\d{4})?)\s*(.*)$")
    amount_re = re.compile(r"(?<!\w)((?:\d{1,3}(?:,\d{2,3})+|\d+)\.\d{2})(?!\w)")
    blocks: list[list[str]] = []
    current: list[str] = []

    for line in lines:
        if start_re.match(line):
            if current:
                blocks.append(current)
            current = [line]
        elif current:
            current.append(line)
    if current:
        blocks.append(current)

    def is_footer_or_header(line: str) -> bool:
        return bool(re.search(
            r"^Generated on\b|^Page \d+\b|^Legends Used\b|^\d+\.\s+[A-Z]{2,}\b|system-generated statement|"
            r"^S\.no\b|^Transaction\b|^date\b|^Cheque No\b|^Description\b|Withdrawal|Deposit|Available\s+Balance",
            line,
            re.I,
        ))

    def infer_first_direction(description: str) -> str:
        upper = description.upper()
        if re.search(r"\b(BY CASH|CASH\s*DEP|PAYMENT FROM|RECD|RECEIVED|DEPOSIT|/CR/)\b", upper):
            return "Receipt"
        if re.search(r"\b(CHG|CHGS|CHARGE|GST|FEE|PAID|PAYMENT|PETROL|DIESEL|BILL|/DR/)\b", upper):
            return "Payment"
        return "Payment"

    parsed_rows: list[dict] = []
    for block in blocks:
        start_match = start_re.match(block[0])
        if not start_match:
            continue
        serial, transaction_id, date_part, first_desc = start_match.groups()
        cursor = 1
        if date_part.endswith("-") and cursor < len(block) and re.fullmatch(r"\d{4}", block[cursor]):
            date_part = f"{date_part}{block[cursor]}"
            cursor += 1
        date = normalize_date(date_part)
        amount_line_index = -1
        amount_tokens: list[str] = []
        for idx in range(len(block) - 1, -1, -1):
            tokens = amount_re.findall(block[idx])
            if len(tokens) >= 2:
                amount_line_index = idx
                amount_tokens = tokens
                break
        if amount_line_index < 0:
            continue
        amount_value = money(amount_tokens[-2])
        balance = money(amount_tokens[-1])
        desc_lines = [first_desc.strip()] if first_desc.strip() else []
        desc_lines.extend(
            line
            for line in block[cursor:amount_line_index]
            if line and not is_footer_or_header(line)
        )
        description = re.sub(r"\s+", " ", " ".join(desc_lines)).strip(" -|")
        parsed_rows.append({
            "serial": serial,
            "transaction_id": transaction_id,
            "date": date,
            "description": description,
            "amount": amount_value,
            "balance": balance,
        })

    entries: list[Entry] = []
    previous_balance = 0.0
    opening_balance = 0.0
    closing_balance = 0.0
    for idx, row in enumerate(parsed_rows):
        amount_value = float(row["amount"])
        balance = float(row["balance"])
        description = str(row["description"])
        if previous_balance:
            change = round(balance - previous_balance, 2)
            if abs(change) >= 0.01:
                amount_value = abs(change)
                voucher_type = "Receipt" if change > 0 else "Payment"
            else:
                voucher_type = infer_first_direction(description)
        else:
            voucher_type = infer_first_direction(description)
            opening_balance = (
                round(balance + amount_value, 2)
                if voucher_type == "Payment"
                else round(balance - amount_value, 2)
            )
        narration_bits = [
            str(row["transaction_id"]),
            description,
        ]
        narration = " ".join(bit for bit in narration_bits if bit).strip()[:220] or f"Imported from {path.name}"
        entries.append(Entry(
            source_file=path.name,
            source_kind="Bank Statement",
            voucher_type=voucher_type,
            date=str(row["date"]),
            party_ledger=DEFAULT_SUSPENSE_LEDGER,
            debit_ledger=bank_ledger_name if voucher_type == "Receipt" else DEFAULT_SUSPENSE_LEDGER,
            credit_ledger=DEFAULT_SUSPENSE_LEDGER if voucher_type == "Receipt" else bank_ledger_name,
            amount=round(amount_value, 2),
            narration=narration,
            confidence="Medium" if row["date"] else "Low",
            needs_review="No" if row["date"] and amount_value else "Yes",
        ))
        previous_balance = balance
        closing_balance = balance

    if not entries:
        return None
    return entries, {
        "file": path.name,
        "kind": "icici_bank_statement_text",
        "transaction_headers": len(blocks),
        "transactions": len(entries),
        "opening_balance": opening_balance,
        "closing_balance": closing_balance,
        "bank_ledger_name": bank_ledger_name,
        "preview": text[:1000],
    }


def parse_bank_statement_text(path: Path, text: str, bank_ledger_override: str = "") -> tuple[list[Entry], dict]:
    hdfc_statement = parse_hdfc_bank_statement_pdf(path, text, bank_ledger_override)
    if hdfc_statement is not None:
        return hdfc_statement
    bob_statement = parse_bob_bank_statement_text(path, text, bank_ledger_override)
    if bob_statement is not None:
        return bob_statement
    icici_statement = parse_icici_bank_statement_text(path, text, bank_ledger_override)
    if icici_statement is not None:
        return icici_statement
    if "Withdrawal (Dr.)" in text and "Deposit (Cr.)" in text:
        return parse_numbered_bank_statement_text(path, text, bank_ledger_override)
    lines = split_inline_transaction_lines([line.strip() for line in text.splitlines() if line.strip()])
    blocks: list[list[str]] = []
    current: list[str] = []
    for line in lines:
        if BANK_TXN_START_RE.match(line):
            if current:
                blocks.append(current)
            current = [line]
        elif current:
            current.append(line)
    if current:
        blocks.append(current)

    bank_ledger_name = bank_ledger_override.strip() or current_bank_ledger()
    entries: list[Entry] = []
    opening_balance = 0.0
    closing_balance = 0.0
    for block in blocks:
        date = normalize_date(" ".join(block[0].split()[:3]))
        amount_line = ""
        amount_index = -1
        debit = 0.0
        credit = 0.0
        for idx in range(len(block) - 1, -1, -1):
            candidate = block[idx]
            if not ("₹" in candidate or re.search(r"\d{1,3}(?:,\d{2,3})+\.\d{2}", candidate) or re.search(r"(?<!\d)\d+\.\d{2}(?!\d)", candidate)):
                continue
            candidate_debit, candidate_credit = parse_bank_amount_line(candidate)
            if candidate_debit or candidate_credit:
                amount_line = candidate
                amount_index = idx
                debit, credit = candidate_debit, candidate_credit
                if not opening_balance:
                    _debit, _credit, balance = parse_bank_amount_columns(candidate)
                    if balance:
                        opening_balance = round(balance + _debit - _credit, 2)
                _debit, _credit, balance = parse_bank_amount_columns(candidate)
                if balance:
                    closing_balance = balance
                break
        amount_value = credit or debit
        if not amount_value:
            continue
        narration_source = block[1:amount_index] if amount_index > 1 else block[1:]
        narration_lines = [line for line in narration_source if line != amount_line and not BANK_NON_AMOUNT_RE.search(line)]
        if not narration_lines and amount_line:
            narration_lines = [re.sub(r"\s+(?:-|\d{1,3}(?:,\d{2,3})+|\d+)(?:\.\d{1,2})?(?:\s+(?:-|\d{1,3}(?:,\d{2,3})+|\d+)(?:\.\d{1,2})?){1,2}\s*$", "", amount_line).strip()]
        narration = " ".join(line for line in narration_lines if line).strip()[:220] or f"Imported from {path.name}"
        party = narration[:80] or "Unknown Party"
        voucher_type = "Receipt" if credit and not debit else "Payment"
        entries.append(Entry(
            source_file=path.name,
            source_kind="Bank Statement",
            voucher_type=voucher_type,
            date=date,
            party_ledger=DEFAULT_SUSPENSE_LEDGER,
            debit_ledger=bank_ledger_name if voucher_type == "Receipt" else DEFAULT_SUSPENSE_LEDGER,
            credit_ledger=DEFAULT_SUSPENSE_LEDGER if voucher_type == "Receipt" else bank_ledger_name,
            amount=amount_value,
            narration=narration,
            confidence="Medium" if date else "Low",
            needs_review="No" if date else "Yes",
        ))

    raw = {
        "file": path.name,
        "kind": "bank_statement_text",
        "transaction_headers": len(blocks),
        "transactions": len(entries),
        "opening_balance": opening_balance,
        "closing_balance": closing_balance,
        "bank_ledger_name": bank_ledger_name,
        "preview": text[:1000],
    }
    if entries:
        return entries, raw
    return parse_generic_bank_statement_text(path, text, bank_ledger_override)


def extract_spreadsheet(path: Path, bank_ledger_override: str = "") -> tuple[list[Entry], dict]:
    if path.suffix.lower() == ".csv":
        df = pd.read_csv(path, dtype=str)
    else:
        df = pd.read_excel(path, dtype=str)
    bank_ledger_name = bank_ledger_override.strip() or current_bank_ledger()
    header_words = re.compile(r"date|particular|narration|description|withdrawal|deposit|debit|credit|amount|balance", re.I)
    recognized = sum(1 for column in df.columns if header_words.search(str(column)))
    if recognized < 2:
        probe = pd.read_csv(path, header=None, dtype=str) if path.suffix.lower() == ".csv" else pd.read_excel(path, header=None, dtype=str)
        for idx, row in probe.head(15).iterrows():
            values = [str(value).strip() for value in row.tolist()]
            if sum(1 for value in values if header_words.search(value)) >= 2:
                df = probe.iloc[idx + 1:].copy()
                df.columns = values
                break
    df = df.dropna(how="all")

    entries: list[Entry] = []
    balances: list[float] = []
    for _, row in df.iterrows():
        row_dict = {str(key).strip(): value for key, value in row.dropna().to_dict().items() if str(key).strip()}
        if not row_dict:
            continue
        entry = classify_bank_row(row_dict, path.name, bank_ledger_name)
        lower = {str(k).lower(): k for k in row_dict.keys()}
        balance_value = 0.0
        for key_lower, original in lower.items():
            if "balance" in key_lower:
                balance_value = money(row_dict.get(original))
                break
        if balance_value:
            balances.append(balance_value)
        if entry.amount > 0 and entry.date:
            entries.append(entry)

    opening_balance = 0.0
    closing_balance = balances[-1] if balances else 0.0
    if entries and balances:
        first = entries[0]
        first_balance = balances[0]
        opening_balance = round(first_balance + first.amount, 2) if first.voucher_type == "Payment" else round(first_balance - first.amount, 2)
    return entries, {
        "file": path.name,
        "kind": "table",
        "rows": len(entries),
        "columns": list(df.columns),
        "opening_balance": opening_balance,
        "closing_balance": closing_balance,
        "bank_ledger_name": bank_ledger_name,
    }


def pdf_reader(path: Path, password: str = "") -> PdfReader:
    reader = PdfReader(str(path))
    if reader.is_encrypted:
        if not password:
            raise ValueError("This PDF is password-protected. Enter its password in the PDF password field and upload it again.")
        if not reader.decrypt(password):
            raise ValueError("The PDF password is incorrect. Check it and upload the file again.")
    return reader


def extract_text_pdf(path: Path, password: str = "") -> str:
    reader = pdf_reader(path, password)
    chunks = []
    for page in reader.pages:
        chunks.append(page.extract_text() or "")
    return "\n\f\n".join(chunks).strip()


def extract_text_pdf_layout(path: Path, password: str = "") -> str:
    reader = pdf_reader(path, password)
    chunks = []
    for page in reader.pages:
        try:
            chunks.append(page.extract_text(extraction_mode="layout") or "")
        except TypeError:
            chunks.append(page.extract_text() or "")
    return "\n\f\n".join(chunks).strip()


def text_is_readable(text: str) -> bool:
    if not text.strip():
        return False
    if text.count("\ufffd") > max(10, len(text) * 0.03):
        return False
    alnum = len(re.findall(r"[A-Za-z0-9]", text))
    return alnum >= 40 and alnum / max(len(text), 1) >= 0.20


def tesseract_command() -> str:
    configured = shutil.which("tesseract")
    if configured:
        return configured
    common = Path(r"C:\Program Files\Tesseract-OCR\tesseract.exe")
    return str(common) if common.exists() else ""


def poppler_bin_path() -> str:
    pdftoppm = shutil.which("pdftoppm")
    if pdftoppm:
        return str(Path(pdftoppm).parent)
    package_root = Path.home() / "AppData" / "Local" / "Microsoft" / "WinGet" / "Packages"
    matches = list(package_root.glob("oschwartz10612.Poppler_*\\poppler-*\\Library\\bin\\pdftoppm.exe"))
    return str(matches[0].parent) if matches else ""


def tesseract_languages() -> str:
    command = tesseract_command()
    if not command:
        return "eng"
    try:
        result = subprocess.run([command, "--list-langs"], capture_output=True, text=True, check=False)
        langs = set(result.stdout.lower().split())
    except Exception:
        langs = set()
    return "eng+hin" if "hin" in langs else "eng"


def crop_non_white(image: Image.Image) -> Image.Image:
    gray = image.convert("L")
    mask = gray.point(lambda pixel: 255 if pixel < 245 else 0)
    bbox = mask.getbbox()
    if not bbox:
        return image
    left, top, right, bottom = bbox
    pad = 20
    left = max(left - pad, 0)
    top = max(top - pad, 0)
    right = min(right + pad, image.width)
    bottom = min(bottom + pad, image.height)
    return image.crop((left, top, right, bottom))


def prepare_ocr_image(image: Image.Image, angle: int) -> Image.Image:
    candidate = crop_non_white(image)
    candidate = candidate.rotate(angle, expand=True) if angle else candidate
    candidate = ImageOps.autocontrast(candidate.convert("L"))
    if candidate.width < 2200:
        scale = 2200 / max(candidate.width, 1)
        candidate = candidate.resize((int(candidate.width * scale), int(candidate.height * scale)), Image.Resampling.LANCZOS)
    candidate = candidate.filter(ImageFilter.SHARPEN)
    return candidate.point(lambda pixel: 255 if pixel > 170 else 0)


def easyocr_reader():
    global EASYOCR_READER
    if EASYOCR_READER is not None:
        return EASYOCR_READER
    try:
        import easyocr
        EASYOCR_READER = easyocr.Reader(["en"], gpu=False, verbose=False)
    except Exception:
        EASYOCR_READER = False
    return EASYOCR_READER or None


def easyocr_image(image: Image.Image) -> str:
    reader = easyocr_reader()
    if not reader:
        return ""
    base = crop_non_white(image.convert("RGB"))
    best_text = ""
    best_score = -1
    for angle in (0, 90, 180, 270):
        rotated = base.rotate(angle, expand=True) if angle else base
        if rotated.width < 2500:
            scale = 2500 / max(rotated.width, 1)
            rotated = rotated.resize((int(rotated.width * scale), int(rotated.height * scale)), Image.Resampling.LANCZOS)
        variants = [rotated]
        for variant in variants:
            token = uuid.uuid4().hex
            image_path = TMP_DIR / f"{token}_easyocr.png"
            try:
                variant.save(image_path)
                lines = reader.readtext(
                    str(image_path),
                    detail=0,
                    paragraph=False,
                    text_threshold=0.3,
                    low_text=0.2,
                    link_threshold=0.2,
                )
                text = "\n".join(str(line) for line in lines)
                score = len(re.findall(r"[A-Za-z0-9]", text))
                score += 100 * sum(word in text.lower() for word in ("total", "amount", "tax", "cgst", "sgst", "igst", "samsung", "oppo", "vivo", "bhawani"))
                if score > best_score:
                    best_score = score
                    best_text = text
            finally:
                try:
                    if image_path.exists():
                        image_path.unlink()
                except OSError:
                    pass
    return best_text


def ocr_image(image: Image.Image) -> str:
    command = tesseract_command()
    if not command:
        return easyocr_image(image)
    language = tesseract_languages()
    best_text = ""
    base_image = image.convert("RGB")
    for angle in (0, 90, 180, 270):
        token = uuid.uuid4().hex
        image_path = TMP_DIR / f"{token}_page.png"
        output_base = TMP_DIR / f"{token}_ocr"
        output_file = output_base.with_suffix(".txt")
        try:
            candidate = prepare_ocr_image(base_image, angle)
            candidate.save(image_path)
            subprocess.run(
                [command, str(image_path), str(output_base), "-l", language, "--psm", "11"],
                stdout=subprocess.DEVNULL,
                stderr=subprocess.DEVNULL,
                check=False,
            )
            text = output_file.read_text(encoding="utf-8", errors="ignore") if output_file.exists() else ""
            if len(text.strip()) > len(best_text.strip()):
                best_text = text
        finally:
            for path in (image_path, output_file):
                try:
                    if path.exists():
                        path.unlink()
                except OSError:
                    pass
    invoice_words = ("total", "amount", "tax", "cgst", "sgst", "igst", "invoice")
    if text_is_readable(best_text) and len(best_text.strip()) > 250 and any(word in best_text.lower() for word in invoice_words):
        return best_text
    easy_text = easyocr_image(image)
    if len(easy_text.strip()) > len(best_text.strip()) or any(word in easy_text.lower() for word in invoice_words):
        return easy_text
    return best_text


def ocr_image_fast(image: Image.Image, language: str = "eng", psm: int = 11) -> str:
    """OCR a normal-orientation bank page once; bank PDFs do not need four rotations."""
    command = tesseract_command()
    if not command:
        return easyocr_image(image)
    token = uuid.uuid4().hex
    image_path = TMP_DIR / f"{token}_fast_page.png"
    output_base = TMP_DIR / f"{token}_fast_ocr"
    output_file = output_base.with_suffix(".txt")
    try:
        # HDFC statement pages are already high-contrast; avoid the 2200px upscale
        # used by invoice OCR because it makes a multi-page bank statement crawl.
        width, height = image.size
        table_crop = image.crop((int(width * 0.03), int(height * 0.18), int(width * 0.98), int(height * 0.95)))
        candidate = ImageOps.autocontrast(crop_non_white(table_crop).convert("L"))
        candidate.save(image_path)
        subprocess.run(
            [command, str(image_path), str(output_base), "-l", language, "--psm", str(psm)],
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
            check=False,
            timeout=8,
            env={**os.environ, "OMP_THREAD_LIMIT": "1"},
        )
        return output_file.read_text(encoding="utf-8", errors="ignore") if output_file.exists() else ""
    except Exception:
        return ""
    finally:
        for candidate in (image_path, output_file):
            try:
                if candidate.exists():
                    candidate.unlink()
            except OSError:
                pass


def extract_text_image(path: Path) -> str:
    try:
        with Image.open(path) as image:
            return ocr_image(image)
    except Exception:
        return ""


def extract_text_scanned_pdf(path: Path) -> str:
    if not tesseract_command():
        return ""
    try:
        file_hash = hashlib.sha256(path.read_bytes()).hexdigest()[:24]
    except OSError:
        file_hash = ""
    poppler_path = poppler_bin_path()
    try:
        kwargs = {"dpi": 120, "first_page": 1, "last_page": 25, "thread_count": 4}
        if poppler_path:
            kwargs["poppler_path"] = poppler_path
        pages = convert_from_path(str(path), **kwargs)
    except Exception:
        return ""
    language = tesseract_languages()
    # Multiple passes recover rows with different OCR layouts. Recovery is
    # reconciled against the source summary when the source provides one.
    passes = (11, 4, 6) if re.search(r"hdfc|bank|statement", path.stem, re.I) else (11,)
    pass_texts: list[str] = []
    workers = min(8, len(pages))
    for psm in passes:
        cache_path = TMP_DIR / f"scanned_pdf_ocr_psm{psm}_v3_{file_hash}.txt" if file_hash else None
        if cache_path is not None and cache_path.exists():
            pass_texts.append(cache_path.read_text(encoding="utf-8", errors="ignore"))
            continue
        with ThreadPoolExecutor(max_workers=workers) as pool:
            page_texts = list(pool.map(lambda page: ocr_image_fast(page, language, psm), pages))
        pass_text = "\n\f\n".join(page_texts).strip()
        if pass_text and cache_path is not None:
            try:
                cache_path.write_text(pass_text, encoding="utf-8")
            except OSError:
                pass
        pass_texts.append(pass_text)
    return "\n\n=== OCR PASS SEPARATOR ===\n\n".join(pass_texts).strip()


def extract_text_file(path: Path, password: str = "") -> str:
    if path.suffix.lower() == ".pdf":
        text = extract_text_pdf(path, password)
        return text if text_is_readable(text) else extract_text_scanned_pdf(path)
    if path.suffix.lower() in {".jpg", ".jpeg", ".png", ".bmp", ".tif", ".tiff", ".webp"}:
        return extract_text_image(path)
    return path.read_text(encoding="utf-8", errors="ignore")


def bill_entry_ledgers(entry_type: str, party: str) -> tuple[str, str, str]:
    raw_kind, separator, raw_note_type = entry_type.strip().lower().partition("|")
    kind = re.sub(r"[\s_-]+", " ", raw_kind)
    note_type = re.sub(r"[\s_-]+", " ", raw_note_type) if separator else ""
    party_ledger = party.strip() or DEFAULT_SUSPENSE_LEDGER
    if not separator and kind in {"credit note", "sale return", "sales return"}:
        kind, note_type = "sale", "credit note"
    elif not separator and kind in {"debit note", "purchase return"}:
        kind, note_type = "purchase", "debit note"

    if kind in {"sale", "sales", "sale bill", "sales bill"}:
        main_ledger = "Sales Accounts"
        regular_voucher_type = "Sales"
    elif kind == "expense":
        main_ledger = "Expense"
        regular_voucher_type = "Payment"
    elif kind in {"asset", "asset purchase"}:
        main_ledger = "Fixed Assets"
        regular_voucher_type = "Purchase"
    else:
        main_ledger = "Purchase Accounts"
        regular_voucher_type = "Purchase"

    if note_type == "debit note":
        return "Debit Note", party_ledger, main_ledger
    if note_type == "credit note":
        return "Credit Note", main_ledger, party_ledger
    if regular_voucher_type == "Sales":
        return regular_voucher_type, party_ledger, main_ledger
    return regular_voucher_type, main_ledger, party_ledger


def bill_main_ledger_parent(voucher_type: str, ledger_name: str) -> str:
    clean = ledger_name.strip().lower()
    if clean in {"fixed assets", "asset", "assets"}:
        return "Fixed Assets"
    if "sales" in clean:
        return "Sales Accounts"
    if "purchase" in clean:
        return "Purchase Accounts"
    if clean in {"expense", "expenses"} or "expense" in clean:
        return "Purchase Accounts" if voucher_type == "Purchase" else "Indirect Expenses"
    if voucher_type in {"Sales", "Credit Note"}:
        return "Sales Accounts"
    return "Purchase Accounts"


def bill_uses_output_tax(voucher_type: str, debit_ledger: str, credit_ledger: str) -> bool:
    main_ledger = credit_ledger if voucher_type in {"Sales", "Debit Note"} else debit_ledger
    return bill_main_ledger_parent(voucher_type, main_ledger) == "Sales Accounts"


def split_bill_texts(text: str) -> list[str]:
    def has_invoice_body(part: str) -> bool:
        item_rows = len(re.findall(r"(?m)^\s*\d+\s*[|/]\s*.+", part))
        return item_rows >= 1 and bool(re.search(r"(?i)\b(hsn|description|goods|amount chargeable|cgst|sgst|igst|total)\b", part))

    raw_parts = [part.strip() for part in re.split(r"(?i)(?=\bTax\s+Invoice\b)", text) if part.strip()]
    parts: list[str] = []
    for part in raw_parts:
        if has_invoice_body(part):
            parts.append(part)
        elif parts:
            parts[-1] = f"{parts[-1]}\n{part}"
    if len(parts) > 1:
        return parts
    page_parts = [part.strip() for part in text.split("\f") if part.strip()]
    good_pages = [part for part in page_parts if has_invoice_body(part)]
    return good_pages if len(good_pages) > 1 else [text]


def entry_from_bill_text(path: Path, text: str, entry_type: str = "purchase", source_name: str = "") -> Entry:
    amount, cgst_amount, sgst_amount, igst_amount, total_amount = extract_bill_amounts(text)
    inventory_items, charge_lines = parse_bill_inventory(text)
    if inventory_items:
        item_total = round(sum(float(item.get("amount", 0) or 0) for item in inventory_items), 2)
        taxable_charges = round(
            sum(float(charge.get("amount", 0) or 0) for charge in charge_lines if str(charge.get("ledger", "")).strip().lower() != "round off"),
            2,
        )
        if item_total:
            amount = round(item_total + taxable_charges, 2)
        known_total = round(
            item_total
            + sum(float(charge.get("amount", 0) or 0) for charge in charge_lines)
            + cgst_amount
            + sgst_amount
            + igst_amount,
            2,
        )
        has_round_off = any(str(charge.get("ledger", "")).strip().lower() == "round off" for charge in charge_lines)
        difference = round((total_amount or known_total) - known_total, 2)
        if not has_round_off and difference:
            charge_lines.append({"ledger": "Round Off", "hsn": "", "amount": difference})
    date = first_date_in_text(text)
    if not date and not re.search(r"total|amount|taxable|cgst|sgst|igst|invoice", text, re.I):
        amount = cgst_amount = sgst_amount = igst_amount = total_amount = 0.0
    if not date and total_amount and total_amount < 100:
        amount = cgst_amount = sgst_amount = igst_amount = total_amount = 0.0
    party = guess_party_from_text(text, path.stem)
    needs_review = "No" if total_amount and date and text.strip() else "Yes"
    confidence = "Medium" if needs_review == "No" else "Low"
    ocr_note = "OCR engine is not installed. Install Tesseract OCR, then upload this scanned/photo bill again."
    narration = " ".join(text.split())[:220] or ocr_note
    voucher_type, debit_ledger, credit_ledger = bill_entry_ledgers(entry_type, DEFAULT_SUSPENSE_LEDGER)
    return Entry(
        source_file=source_name or path.name,
        source_kind="Bill",
        voucher_type=voucher_type,
        date=date,
        party_ledger=DEFAULT_SUSPENSE_LEDGER,
        debit_ledger=debit_ledger,
        credit_ledger=credit_ledger,
        amount=amount,
        narration=narration,
        confidence=confidence,
        needs_review=needs_review,
        cgst_amount=cgst_amount,
        sgst_amount=sgst_amount,
        igst_amount=igst_amount,
        total_amount=total_amount,
        inventory_items=inventory_items,
        charge_lines=charge_lines,
    )


def extract_bill_spreadsheet(path: Path, entry_type: str = "purchase", sheet_name: str | int | None = None) -> tuple[list[Entry], dict]:
    def clean_cell(value: object) -> str:
        if value is None:
            return ""
        text = str(value).strip()
        return "" if text.lower() in {"", "nan", "nat", "none"} else text

    def looks_like_gstin(value: object) -> bool:
        return bool(GSTIN_RE.fullmatch(clean_cell(value).upper()))

    def usable_ledger_name(value: object) -> str:
        text = clean_cell(value)
        if not text or looks_like_gstin(text):
            return ""
        if normalize_date(text):
            return ""
        if re.fullmatch(r"[\d\s./\\-]+", text):
            return ""
        if re.search(r"\b(gstin|gst\s*no|bill\s*no|invoice\s*no|hsn|sac)\b", text, re.I):
            return ""
        return text

    def consolidate_invoice_entries(entries: list[Entry]) -> list[Entry]:
        grouped: dict[tuple[str, str, str, str], Entry] = {}
        unnumbered: list[Entry] = []
        duplicate_keys: set[tuple[str, str, str, str]] = set()
        for entry in entries:
            voucher_number = (entry.voucher_number or "").strip()
            if not voucher_number:
                unnumbered.append(entry)
                continue
            key = (
                entry.voucher_type.strip().lower(),
                entry.date,
                entry.party_ledger.strip().lower(),
                voucher_number.lower(),
            )
            existing = grouped.get(key)
            if existing is None:
                grouped[key] = entry
                continue
            duplicate_keys.add(key)
            existing.amount = round(existing.amount + entry.amount, 2)
            existing.cgst_amount = round(existing.cgst_amount + entry.cgst_amount, 2)
            existing.sgst_amount = round(existing.sgst_amount + entry.sgst_amount, 2)
            existing.igst_amount = round(existing.igst_amount + entry.igst_amount, 2)
            charge_totals: dict[str, float] = {}
            for charge in existing.charge_lines + entry.charge_lines:
                ledger = str(charge.get("ledger", "")).strip()
                if ledger:
                    charge_totals[ledger] = round(
                        charge_totals.get(ledger, 0.0) + float(charge.get("amount", 0) or 0),
                        2,
                    )
            existing.charge_lines = [
                {"ledger": ledger, "hsn": "", "amount": amount}
                for ledger, amount in charge_totals.items()
                if amount
            ]
            existing.needs_review = "Yes" if "Yes" in {existing.needs_review, entry.needs_review} else "No"
            existing.confidence = "Low" if "Low" in {existing.confidence, entry.confidence} else existing.confidence
        for key in duplicate_keys:
            entry = grouped[key]
            charge_total = sum(float(charge.get("amount", 0) or 0) for charge in entry.charge_lines)
            entry.total_amount = round(
                entry.amount + entry.cgst_amount + entry.sgst_amount + entry.igst_amount + charge_total,
                2,
            )
        return list(grouped.values()) + unnumbered

    repaired_path: Path | None = None

    def repair_malformed_xlsx(source: Path) -> Path:
        nonlocal repaired_path
        if repaired_path is not None and repaired_path.exists():
            return repaired_path
        target = TMP_DIR / f"{source.stem}_{source.stat().st_mtime_ns}_repaired.xlsx"
        if target.exists():
            repaired_path = target
            return target
        namespace_map = {
            "x14": "http://schemas.microsoft.com/office/spreadsheetml/2009/9/main",
            "x15": "http://schemas.microsoft.com/office/spreadsheetml/2010/11/main",
            "xr": "http://schemas.microsoft.com/office/spreadsheetml/2014/revision",
            "xr2": "http://schemas.microsoft.com/office/spreadsheetml/2015/revision2",
            "xr3": "http://schemas.microsoft.com/office/spreadsheetml/2016/revision3",
        }
        with zipfile.ZipFile(source, "r") as input_zip, zipfile.ZipFile(target, "w", zipfile.ZIP_DEFLATED) as output_zip:
            for item in input_zip.infolist():
                payload = input_zip.read(item.filename)
                if item.filename.endswith(".xml"):
                    text = payload.decode("utf-8", errors="replace")
                    root_match = re.search(r"<(?:\w+:)?(?:workbook|worksheet|styleSheet|sst)\b[^>]*>", text)
                    if root_match:
                        root = root_match.group(0)
                        declarations: list[str] = []
                        for prefix in sorted(set(re.findall(r"</?([A-Za-z_][\w.-]*):", text))):
                            uri = namespace_map.get(prefix)
                            if uri and not re.search(rf"\bxmlns:{re.escape(prefix)}\s*=", root):
                                declarations.append(f' xmlns:{prefix}="{uri}"')
                        if declarations:
                            patched_root = root[:-1] + "".join(declarations) + ">"
                            text = text[:root_match.start()] + patched_root + text[root_match.end():]
                            payload = text.encode("utf-8")
                output_zip.writestr(item, payload)
        repaired_path = target
        return target

    def spreadsheet_frame(header: int | None = 0) -> pd.DataFrame:
        if path.suffix.lower() == ".csv":
            return pd.read_csv(path, header=header, dtype=str)
        try:
            return pd.read_excel(path, header=header, dtype=str, sheet_name=sheet_name)
        except Exception as exc:
            if path.suffix.lower() != ".xlsx" or not re.search(r"namespace prefix|unbound prefix", str(exc), re.I):
                if path.suffix.lower() == ".xls" and re.search(r"xlrd", str(exc), re.I):
                    raise ValueError(
                        "This old .xls file needs the xlrd library. Run: python -m pip install -r requirements.txt"
                    ) from exc
                raise
            return pd.read_excel(repair_malformed_xlsx(path), header=header, dtype=str, sheet_name=sheet_name)

    if path.suffix.lower() in {".xlsx", ".xls"} and sheet_name is None:
        try:
            sheet_names = pd.ExcelFile(path).sheet_names
        except Exception as exc:
            if path.suffix.lower() == ".xlsx" and re.search(r"namespace prefix|unbound prefix", str(exc), re.I):
                try:
                    sheet_names = pd.ExcelFile(repair_malformed_xlsx(path)).sheet_names
                except Exception:
                    sheet_names = []
            else:
                sheet_names = []
        normalized_sheet_names = {str(name).strip().upper() for name in sheet_names}
        gstr2b_register = (
            entry_type.strip().lower() != "sale"
            and "B2B" in normalized_sheet_names
            and normalized_sheet_names.intersection({
                "CDNR",
                "CDNRA",
                "B2B-CDNR",
                "B2B-CDNRA",
                "ITC AVAILABLE",
            })
        )
        if gstr2b_register:
            # GST return exports keep purchase invoices and credit/debit notes in
            # separate registers. The bill importer represents the main B2B
            # purchase register; importing CDNR here would reduce Purchase
            # Accounts and make it disagree with the B2B taxable-value total.
            sheet_names = [name for name in sheet_names if str(name).strip().upper() == "B2B"]
        all_entries: list[Entry] = []
        raw_sheets: list[dict] = []
        for one_sheet in sheet_names:
            entries, raw = extract_bill_spreadsheet(path, entry_type, one_sheet)
            useful_entries = [entry for entry in entries if entry.amount or entry.total_amount or entry.date]
            if useful_entries:
                all_entries.extend(useful_entries)
                raw["sheet"] = one_sheet
                raw_sheets.append(raw)
        if all_entries:
            return all_entries, {
                "file": path.name,
                "kind": "multi_sheet_bill_table",
                "entry_type": entry_type,
                "rows": len(all_entries),
                "source_rows": sum(int(raw.get("source_rows", raw.get("rows", 0)) or 0) for raw in raw_sheets),
                "source_total": round(sum(float(raw.get("source_total", 0) or 0) for raw in raw_sheets), 2),
                "generated_total": round(sum(
                    bill_accounting_sign(entry) * (entry.total_amount or entry.amount)
                    for entry in all_entries
                ), 2),
                "sheets": raw_sheets,
            }
        if sheet_names:
            sheet_name = sheet_names[0]

    def gstr2b_entries(probe: pd.DataFrame) -> tuple[list[Entry], dict] | None:
        for header_idx, row in probe.head(30).iterrows():
            header_values = [clean_cell(value).lower() for value in row.tolist()]
            if "gstin of supplier" not in header_values or "trade/legal name" not in header_values:
                continue
            next_header_values = (
                [clean_cell(value).lower() for value in probe.iloc[int(header_idx) + 1].tolist()]
                if int(header_idx) + 1 < len(probe)
                else []
            )
            if not any("invoice number" in value or "invoice no" in value for value in header_values + next_header_values):
                continue

            # GSTR-2B exports use merged two-row headers. For example,
            # "Invoice Details" is on the first row while "Invoice number",
            # "Invoice Date", and "Invoice Value" are on the second row.
            combined_headers = [
                re.sub(r"\s+", " ", f"{parent} {child}").strip()
                for parent, child in zip(
                    header_values,
                    next_header_values + [""] * max(0, len(header_values) - len(next_header_values)),
                )
            ]

            def header_index(names: Iterable[str]) -> int | None:
                for idx, value in enumerate(combined_headers):
                    text = value.strip()
                    if any(text == name or name in text for name in names):
                        return idx
                return None

            gstin_idx = header_index(["gstin of supplier"])
            party_idx = header_index(["trade/legal name", "trade name", "legal name"])
            invoice_idx = header_index(["invoice number", "invoice no", "bill no", "bill number"])
            date_idx = header_index(["invoice date", "bill date", "date"])
            invoice_value_idx = header_index(["invoice value", "total amount", "invoice amount"])
            taxable_value_idx = header_index(["taxable value", "taxable amount", "basic amount"])
            igst_idx = header_index(["integrated tax", "igst"])
            cgst_idx = header_index(["central tax", "cgst"])
            sgst_idx = header_index(["state/ut tax", "sgst", "utgst", "state tax"])

            entries: list[Entry] = []
            for _, data_row in probe.iloc[int(header_idx) + 2:].iterrows():
                values = data_row.tolist()
                supplier_gstin = clean_cell(values[gstin_idx] if gstin_idx is not None and gstin_idx < len(values) else "")
                party = usable_ledger_name(values[party_idx] if party_idx is not None and party_idx < len(values) else "") or DEFAULT_SUSPENSE_LEDGER
                invoice_no = clean_cell(values[invoice_idx] if invoice_idx is not None and invoice_idx < len(values) else "")
                date = normalize_date(values[date_idx] if date_idx is not None and date_idx < len(values) else "")
                total_amount = money(values[invoice_value_idx] if invoice_value_idx is not None and invoice_value_idx < len(values) else "")
                amount = money(values[taxable_value_idx] if taxable_value_idx is not None and taxable_value_idx < len(values) else "")
                igst_amount = money(values[igst_idx] if igst_idx is not None and igst_idx < len(values) else "")
                cgst_amount = money(values[cgst_idx] if cgst_idx is not None and cgst_idx < len(values) else "")
                sgst_amount = money(values[sgst_idx] if sgst_idx is not None and sgst_idx < len(values) else "")
                gst_amount = round(cgst_amount + sgst_amount + igst_amount, 2)
                if not amount and total_amount:
                    amount = round(total_amount - gst_amount, 2) if gst_amount else total_amount
                if not total_amount and (amount or gst_amount):
                    total_amount = round(amount + gst_amount, 2)
                if not (date or total_amount or amount):
                    continue
                if not invoice_no or not date:
                    raise ValueError(
                        "GSTR-2B invoice row is missing Invoice number or Invoice Date. "
                        "Check the workbook's two-row Invoice Details header."
                    )
                voucher_type, debit_ledger, credit_ledger = bill_entry_ledgers(entry_type, party)
                narration_bits = [f"GSTR-2B invoice {invoice_no}" if invoice_no else "", f"GSTIN {supplier_gstin}" if supplier_gstin else ""]
                entries.append(Entry(
                    source_file=path.name,
                    source_kind="Bill",
                    voucher_type=voucher_type,
                    date=date,
                    party_ledger=party,
                    debit_ledger=debit_ledger,
                    credit_ledger=credit_ledger,
                    amount=amount,
                    narration=" ".join(bit for bit in narration_bits if bit)[:220] or f"Imported from {path.name}",
                    confidence="Medium" if date and total_amount else "Low",
                    needs_review="No" if date and total_amount else "Yes",
                    cgst_amount=cgst_amount,
                    sgst_amount=sgst_amount,
                    igst_amount=igst_amount,
                    total_amount=total_amount,
                    voucher_number=invoice_no[:80],
                    party_gstin=supplier_gstin.upper()[:15] if GSTIN_RE.fullmatch(supplier_gstin.upper()) else "",
                ))
            entries = consolidate_invoice_entries(entries)
            if entries and any(not entry.voucher_number for entry in entries):
                raise ValueError("GSTR-2B parsing produced a blank voucher number.")
            return entries, {
                "file": path.name,
                "kind": "gstr2b_bill_table",
                "entry_type": entry_type,
                "rows": len(entries),
                "source_rows": len(entries),
                "source_total": round(sum((entry.total_amount or entry.amount) for entry in entries), 2),
                "generated_total": round(sum((entry.total_amount or entry.amount) for entry in entries), 2),
                "columns": [
                    "GSTIN of supplier",
                    "Trade/Legal name",
                    "Invoice number",
                    "Invoice type",
                    "Invoice Date",
                    "Invoice Value",
                    "Taxable Value",
                    "Integrated Tax",
                    "Central Tax",
                    "State/UT Tax",
                ],
            }
        return None

    def gstr1_entries(probe: pd.DataFrame) -> tuple[list[Entry], dict] | None:
        def header_index(header_values: list[str], names: Iterable[str]) -> int | None:
            for idx, value in enumerate(header_values):
                text = re.sub(r"\s+", " ", value.lower()).strip()
                if any(name in text for name in names):
                    return idx
            return None

        def rate_header_index(header_values: list[str]) -> int | None:
            exact_candidates: list[int] = []
            fallback_candidates: list[int] = []
            for idx, value in enumerate(header_values):
                text = re.sub(r"\s+", " ", value.lower()).strip(" -:|")
                if text in {"rate", "tax rate", "gst rate"}:
                    exact_candidates.append(idx)
                elif "rate" in text and "applicable" not in text:
                    fallback_candidates.append(idx)
            return (exact_candidates or fallback_candidates or [None])[0]

        def column_value(values: list[object], idx: int | None) -> object:
            return values[idx] if idx is not None and idx < len(values) else ""

        def rate_value(value: object) -> float:
            text = clean_cell(value).replace("%", "").strip()
            return money(text)

        def place_state_code(value: object) -> str:
            text = clean_cell(value)
            match = re.search(r"\b(\d{2})\b", text)
            if match:
                return match.group(1)
            for code, state in GST_STATE_NAMES.items():
                if state and state.lower() in text.lower():
                    return code
            return ""

        def split_tax_for_sales(taxable: float, rate: float, party_gstin: str, place_supply: str) -> tuple[float, float, float]:
            tax_total = round(taxable * rate / 100, 2) if taxable and rate else 0.0
            if not tax_total:
                return 0.0, 0.0, 0.0
            state_code = place_state_code(place_supply) or (party_gstin[:2] if GSTIN_RE.fullmatch(party_gstin) else "")
            # This bot is used for Rajasthan companies. GSTR-1 gives the buyer
            # state/place of supply, so 08 means local sale; other states mean IGST.
            if state_code and state_code != "08":
                return 0.0, 0.0, tax_total
            cgst = round(tax_total / 2, 2)
            return cgst, round(tax_total - cgst, 2), 0.0

        for header_idx, row in probe.head(40).iterrows():
            header_values = [clean_cell(value).lower() for value in row.tolist()]
            next_header_values = (
                [clean_cell(value).lower() for value in probe.iloc[int(header_idx) + 1].tolist()]
                if int(header_idx) + 1 < len(probe)
                else []
            )
            compact_gstr1_register = (
                any(value == "gstin" for value in header_values)
                and any(value in {"desc", "description", "party", "party name", "customer", "customer name"} for value in header_values)
            )
            has_recipient_gstin = any(
                ("gstin" in value and ("recipient" in value or "receiver" in value or "uin" in value))
                for value in header_values
            ) or compact_gstr1_register
            has_invoice = any(
                (("invoice" in value or "note" in value or "document" in value) and ("number" in value or "no" in value))
                for value in header_values
            )
            has_taxable = any("taxable" in value for value in header_values)
            if not (has_recipient_gstin and has_invoice and has_taxable):
                continue

            gstin_idx = header_index(header_values, [
                "gstin/uin of recipient",
                "gstin uin of recipient",
                "gstin of recipient",
                "gstin/uin",
                "recipient gstin",
                "receiver gstin",
                "gstin",
            ])
            party_idx = header_index(header_values, [
                "receiver name",
                "recipient name",
                "trade/legal name",
                "trade name",
                "legal name",
                "party name",
                "customer name",
                "description",
                "desc",
                "name",
            ])
            invoice_idx = header_index(header_values, [
                "invoice number",
                "invoice no",
                "note number",
                "note no",
                "bill number",
                "bill no",
                "document number",
                "document no",
            ])
            date_idx = header_index(header_values, [
                "invoice date",
                "note date",
                "bill date",
                "document date",
                "date",
            ])
            invoice_value_idx = header_index(header_values, [
                "invoice value",
                "note value",
                "total amount",
                "grand total",
                "bill amount",
                "net amount",
            ])
            summary_amount_idx = next(
                (
                    idx
                    for idx, value in enumerate(header_values)
                    if re.sub(r"\s+", " ", value.lower()).strip() == "amount"
                ),
                invoice_value_idx,
            )
            taxable_idx = header_index(header_values, [
                "taxable value",
                "taxable amount",
                "basic amount",
            ])
            rate_idx = rate_header_index(header_values)
            place_idx = header_index(header_values, [
                "place of supply",
                "pos",
                "local/ central",
                "local/central",
                "state",
            ])

            def tax_amount_index(names: Iterable[str]) -> int | None:
                candidates: list[int] = []
                for idx, value in enumerate(header_values):
                    text = re.sub(r"\s+", " ", value).strip()
                    if any(name in text for name in names):
                        candidates.append(idx)
                for idx in candidates:
                    child = next_header_values[idx] if idx < len(next_header_values) else ""
                    next_child = next_header_values[idx + 1] if idx + 1 < len(next_header_values) else ""
                    next_parent = header_values[idx + 1] if idx + 1 < len(header_values) else ""
                    if "amount" in child:
                        return idx
                    if not next_parent and "amount" in next_child:
                        return idx + 1
                return candidates[0] if candidates else None

            igst_idx = tax_amount_index(["integrated tax", "igst"])
            cgst_idx = tax_amount_index(["central tax", "cgst"])
            sgst_idx = tax_amount_index(["state/ut tax", "state tax", "sgst", "utgst"])
            cess_idx = header_index(header_values, ["cess amount", "cess"])

            child_header_count = sum(
                1 for value in next_header_values if value in {"amount", "%age", "percentage", "rate"}
            )
            data_start = int(header_idx) + (2 if child_header_count >= 2 else 1)
            groups: dict[tuple[str, str, str, str], dict] = {}
            current: dict | None = None
            credit_note_section = False
            current_section = ""
            source_summaries: dict[str, dict[str, float]] = {}
            source_rows = 0
            summary_pattern = re.compile(
                r"\b(?:b2b|b2c|nil rated|exempted|export invoices?|tax liability|set/?off tax|gross total|net total)\b",
                re.I,
            )
            for _, data_row in probe.iloc[data_start:].iterrows():
                values = data_row.tolist()
                raw_party = clean_cell(column_value(values, party_idx))
                raw_invoice = clean_cell(column_value(values, invoice_idx))
                raw_date = column_value(values, date_idx)
                row_date = normalize_date(raw_date)
                row_gstin = clean_cell(column_value(values, gstin_idx)).upper()[:15]
                invoice_value = money(column_value(values, invoice_value_idx))
                taxable_amount = money(column_value(values, taxable_idx))
                rate = rate_value(column_value(values, rate_idx))
                place_supply = clean_cell(column_value(values, place_idx))
                cgst_amount = money(column_value(values, cgst_idx))
                sgst_amount = money(column_value(values, sgst_idx))
                igst_amount = money(column_value(values, igst_idx))
                cess_amount = money(column_value(values, cess_idx))

                summary_label = re.sub(r"\s+", " ", raw_party.lower()).strip()
                summary_key = ""
                if summary_label == "b2b":
                    summary_key = "b2b"
                    current_section = "b2b"
                elif "b2c (large)" in summary_label:
                    summary_key = "b2c_large"
                    current_section = "b2c_large"
                elif "b2c (small)" in summary_label:
                    summary_key = "b2c_small"
                    current_section = "b2c_small"
                elif "nil rated" in summary_label or "exempted" in summary_label:
                    summary_key = "nil_exempt"
                    current_section = "nil_exempt"
                elif "export invoice" in summary_label:
                    summary_key = "exports"
                    current_section = "exports"
                elif "tax liability on advance" in summary_label:
                    summary_key = "advance_tax"
                    current_section = "advance_tax"
                elif "set/off tax on advance" in summary_label or "set off tax on advance" in summary_label:
                    summary_key = "advance_adjustment"
                    current_section = "advance_adjustment"
                elif summary_label == "gross total":
                    summary_key = "gross"
                elif "credit/debit note" in summary_label or "refund vouche" in summary_label:
                    summary_key = "credit_notes"
                    current_section = "credit_notes"
                elif summary_label == "net total":
                    summary_key = "net"
                if summary_key and not raw_invoice:
                    source_summaries[summary_key] = {
                        "invoice_total": money(column_value(values, summary_amount_idx)),
                        "taxable": taxable_amount,
                        "cgst": cgst_amount,
                        "sgst": sgst_amount,
                        "igst": igst_amount,
                        "cess": cess_amount,
                    }

                if re.search(r"credit/debit note|refund voucher", raw_party, re.I) and not raw_invoice:
                    credit_note_section = True
                    current = None
                    continue
                if summary_pattern.search(raw_party) and not raw_invoice:
                    current = None
                    continue

                if raw_invoice and row_date:
                    party = usable_ledger_name(raw_party) or DEFAULT_SUSPENSE_LEDGER
                    voucher_type = "Credit Note" if credit_note_section else "Sales"
                    key = (voucher_type.lower(), row_date, party.lower(), raw_invoice.lower())
                    current = groups.setdefault(key, {
                        "voucher_type": voucher_type,
                        "date": row_date,
                        "party": party,
                        "gstin": row_gstin if GSTIN_RE.fullmatch(row_gstin) else "",
                        "invoice_no": raw_invoice,
                        "invoice_value": invoice_value,
                        "place_supply": place_supply,
                        "section": current_section,
                        "rates": set(),
                        "amount": 0.0,
                        "cgst": 0.0,
                        "sgst": 0.0,
                        "igst": 0.0,
                        "cess": 0.0,
                    })
                    if invoice_value:
                        current["invoice_value"] = invoice_value
                    if GSTIN_RE.fullmatch(row_gstin):
                        current["gstin"] = row_gstin
                    if place_supply:
                        current["place_supply"] = place_supply
                elif current is None:
                    continue

                if not (taxable_amount or cgst_amount or sgst_amount or igst_amount or cess_amount):
                    continue
                source_rows += 1
                active_gstin = str(current.get("gstin", ""))
                active_place = str(current.get("place_supply", ""))
                if not (cgst_amount or sgst_amount or igst_amount) and taxable_amount and rate:
                    cgst_amount, sgst_amount, igst_amount = split_tax_for_sales(
                        taxable_amount,
                        rate,
                        active_gstin,
                        active_place,
                    )
                current["amount"] = round(float(current["amount"]) + taxable_amount, 2)
                current["cgst"] = round(float(current["cgst"]) + cgst_amount, 2)
                current["sgst"] = round(float(current["sgst"]) + sgst_amount, 2)
                current["igst"] = round(float(current["igst"]) + igst_amount, 2)
                current["cess"] = round(float(current["cess"]) + cess_amount, 2)
                if rate:
                    current["rates"].add(rate)

            entries: list[Entry] = []
            for group in groups.values():
                party = str(group["party"])
                voucher_type = str(group["voucher_type"])
                component_total = round(
                    float(group["amount"]) + float(group["cgst"]) + float(group["sgst"])
                    + float(group["igst"]) + float(group["cess"]),
                    2,
                )
                total_amount = float(group["invoice_value"]) or component_total
                if voucher_type == "Credit Note":
                    debit_ledger, credit_ledger = party, "Sales Accounts"
                else:
                    _, debit_ledger, credit_ledger = bill_entry_ledgers("sale", party)
                rate_text = ", ".join(f"{value:g}" for value in sorted(group["rates"]))
                narration_bits = [
                    f"Invoice No. {group['invoice_no']}",
                    f"GSTIN {group['gstin']}" if group["gstin"] else "",
                    f"Place of Supply {group['place_supply']}" if group["place_supply"] else "",
                    f"Rate (%): {rate_text}" if rate_text else "",
                    f"Imported from {path.name}",
                ]
                balanced = abs(total_amount - component_total) <= 1.0
                entries.append(Entry(
                    source_file=path.name,
                    source_kind="Bill",
                    voucher_type=voucher_type,
                    date=str(group["date"]),
                    party_ledger=party,
                    debit_ledger=debit_ledger,
                    credit_ledger=credit_ledger,
                    amount=float(group["amount"]),
                    narration=" | ".join(bit for bit in narration_bits if bit)[:220],
                    confidence="Medium" if balanced and party != DEFAULT_SUSPENSE_LEDGER else "Low",
                    needs_review="No" if balanced and party != DEFAULT_SUSPENSE_LEDGER else "Yes",
                    cgst_amount=float(group["cgst"]),
                    sgst_amount=float(group["sgst"]),
                    igst_amount=float(group["igst"]),
                    total_amount=total_amount,
                    charge_lines=[{"ledger": "Output Cess", "hsn": "", "amount": float(group["cess"])}] if group["cess"] else [],
                    voucher_number=str(group["invoice_no"])[:80],
                    party_gstin=str(group["gstin"]),
                ))
            if not entries:
                continue

            def generated_summary(section: str) -> dict[str, float]:
                selected = [
                    entry
                    for entry, group in zip(entries, groups.values())
                    if section == "net"
                    or (section == "gross" and entry.voucher_type != "Credit Note")
                    or (section == "credit_notes" and entry.voucher_type == "Credit Note")
                    or str(group.get("section", "")) == section
                ]
                signs = [
                    -1.0 if section == "net" and entry.voucher_type == "Credit Note" else 1.0
                    for entry in selected
                ]
                return {
                    "invoice_total": round(sum(sign * (entry.total_amount or entry.amount) for sign, entry in zip(signs, selected)), 2),
                    "taxable": round(sum(sign * entry.amount for sign, entry in zip(signs, selected)), 2),
                    "cgst": round(sum(sign * entry.cgst_amount for sign, entry in zip(signs, selected)), 2),
                    "sgst": round(sum(sign * entry.sgst_amount for sign, entry in zip(signs, selected)), 2),
                    "igst": round(sum(sign * entry.igst_amount for sign, entry in zip(signs, selected)), 2),
                    "cess": round(sum(
                        sign * sum(float(charge.get("amount", 0) or 0) for charge in entry.charge_lines)
                        for sign, entry in zip(signs, selected)
                    ), 2),
                }

            reconciliation: dict[str, dict[str, float]] = {}
            for section in (
                "b2b",
                "b2c_large",
                "b2c_small",
                "nil_exempt",
                "exports",
                "advance_tax",
                "advance_adjustment",
                "gross",
                "credit_notes",
                "net",
            ):
                expected = source_summaries.get(section)
                if expected is None:
                    continue
                actual = generated_summary(section)
                reconciliation[section] = {**actual}
                for metric, expected_value in expected.items():
                    difference = round(actual.get(metric, 0.0) - expected_value, 2)
                    if abs(difference) > 0.05:
                        raise ValueError(
                            f"GSTR-1 reconciliation failed for {section} {metric}: "
                            f"source {expected_value:.2f}, generated {actual.get(metric, 0.0):.2f}."
                        )
            signed_total = round(sum(bill_accounting_sign(entry) * (entry.total_amount or entry.amount) for entry in entries), 2)
            return entries, {
                "file": path.name,
                "kind": "gstr1_sales_table",
                "entry_type": "sale",
                "rows": len(entries),
                "source_rows": len(entries),
                "source_line_rows": source_rows,
                "source_total": signed_total,
                "generated_total": signed_total,
                "source_breakdown": source_summaries,
                "generated_breakdown": reconciliation,
                "columns": [clean_cell(value) for value in row.tolist()],
            }
        return None

    def ledger_register_entries(probe: pd.DataFrame) -> tuple[list[Entry], dict] | None:
        def header_index(values: list[str], names: Iterable[str]) -> int | None:
            for idx, value in enumerate(values):
                text = value.lower().strip()
                if any(text == name or name in text for name in names):
                    return idx
            return None

        def party_from_particulars(text: str) -> str:
            clean = re.sub(r"\s+", " ", text).strip()
            match = re.search(r"\b(?:bill|invoice)\s*no\.?\s*[:#-]?\s*\S+\s+(.+)$", clean, re.I)
            if match:
                clean = match.group(1).strip()
            clean = re.sub(r"^\S*[/\\-]?\d+\S*\s+", "", clean).strip()
            return usable_ledger_name(clean) or DEFAULT_SUSPENSE_LEDGER

        for header_idx, row in probe.head(40).iterrows():
            values = [clean_cell(value) for value in row.tolist()]
            date_idx = header_index(values, ["date"])
            type_idx = header_index(values, ["type", "voucher type", "vch type"])
            particulars_idx = header_index(values, ["particulars", "particular", "narration", "description"])
            debit_idx = header_index(values, ["debit", "dr"])
            credit_idx = header_index(values, ["credit", "cr"])
            balance_idx = header_index(values, ["balance"])
            if date_idx is None or particulars_idx is None or debit_idx is None:
                continue
            if credit_idx is None and balance_idx is None:
                continue

            numeric_dates: list[tuple[int, int, int | str]] = []
            period_start, period_end = extract_report_period(" ".join(str(clean_cell(value)) for value in probe.head(20).fillna("").to_numpy().flatten()))
            for _, data_row in probe.iloc[int(header_idx) + 1:int(header_idx) + 60].iterrows():
                cells = data_row.tolist()
                raw_date = clean_cell(cells[date_idx] if date_idx < len(cells) else "")
                match = re.fullmatch(r"(\d{1,2})[/-](\d{1,2})[/-](\d{2,4})", raw_date)
                if match:
                    numeric_dates.append((int(match.group(1)), int(match.group(2)), match.group(3)))
            month_first_dates = choose_month_first_dates(numeric_dates, period_start, period_end) if len(numeric_dates) >= 3 else False

            def register_date(value: object) -> str:
                text = clean_cell(value)
                if re.fullmatch(r"(\d{1,2})[/-](\d{1,2})[/-](\d{2,4})", text):
                    parsed = normalize_numeric_date_text(text, month_first=month_first_dates)
                    if parsed:
                        return parsed
                return normalize_date(value)

            entries: list[Entry] = []
            for _, data_row in probe.iloc[int(header_idx) + 1:].iterrows():
                cells = data_row.tolist()
                date = register_date(cells[date_idx] if date_idx < len(cells) else "")
                particulars = clean_cell(cells[particulars_idx] if particulars_idx < len(cells) else "")
                row_type = clean_cell(cells[type_idx] if type_idx is not None and type_idx < len(cells) else "").lower()
                debit = money(cells[debit_idx] if debit_idx < len(cells) else "")
                credit = money(cells[credit_idx] if credit_idx is not None and credit_idx < len(cells) else "")
                if not date or re.search(r"\b(opening|closing)\s+balance\b", particulars, re.I):
                    continue
                if not (debit or credit):
                    continue

                if "sale" in row_type:
                    voucher_type = "Sales"
                    party = party_from_particulars(particulars)
                    amount = debit or credit
                    debit_ledger = party
                    credit_ledger = "Sales Accounts"
                elif "purchase" in row_type:
                    voucher_type = "Purchase"
                    party = party_from_particulars(particulars)
                    amount = debit or credit
                    debit_ledger = "Purchase Accounts"
                    credit_ledger = party
                else:
                    party = party_from_particulars(particulars)
                    voucher_type, debit_ledger, credit_ledger = bill_entry_ledgers(entry_type, party)
                    amount = debit or credit

                entries.append(Entry(
                    source_file=path.name,
                    source_kind="Bill",
                    voucher_type=voucher_type,
                    date=date,
                    party_ledger=party,
                    debit_ledger=debit_ledger,
                    credit_ledger=credit_ledger,
                    amount=amount,
                    narration=particulars[:220] or f"Imported from {path.name}",
                    confidence="Medium",
                    needs_review="No",
                    cgst_amount=0.0,
                    sgst_amount=0.0,
                    igst_amount=0.0,
                    total_amount=amount,
                ))
            if entries:
                return entries, {
                    "file": path.name,
                    "kind": "ledger_register_bill_table",
                    "entry_type": entry_type,
                    "rows": len(entries),
                    "source_rows": len(entries),
                    "source_total": round(sum((entry.total_amount or entry.amount) for entry in entries), 2),
                    "generated_total": round(sum((entry.total_amount or entry.amount) for entry in entries), 2),
                    "columns": values,
                }
        return None

    probe = spreadsheet_frame(header=None)
    gstr1_result = gstr1_entries(probe)
    if gstr1_result is not None:
        return gstr1_result
    gstr2b_result = gstr2b_entries(probe)
    if gstr2b_result is not None:
        return gstr2b_result
    ledger_register_result = ledger_register_entries(probe)
    if ledger_register_result is not None:
        return ledger_register_result

    def unique_headers(headers: list[str]) -> list[str]:
        seen: dict[str, int] = {}
        cleaned: list[str] = []
        for idx, header in enumerate(headers):
            name = re.sub(r"\s+", " ", clean_cell(header)).strip(" -:|")
            if not name or name.lower() in {"nan", "none"}:
                name = f"Column {idx + 1}"
            key = name.lower()
            seen[key] = seen.get(key, 0) + 1
            cleaned.append(name if seen[key] == 1 else f"{name} {seen[key]}")
        return cleaned

    def flattened_header_frame(probe_frame: pd.DataFrame) -> pd.DataFrame | None:
        for idx, row in probe_frame.head(25).iterrows():
            parent_values = [clean_cell(value) for value in row.tolist()]
            if sum(1 for value in parent_values if header_words.search(value)) < 2:
                continue
            next_values = (
                [clean_cell(value) for value in probe_frame.iloc[int(idx) + 1].tolist()]
                if int(idx) + 1 < len(probe_frame)
                else []
            )
            child_score = sum(1 for value in next_values if header_words.search(value))
            use_child_row = child_score >= 2
            filled_parents: list[str] = []
            last_parent = ""
            for value in parent_values:
                if value:
                    last_parent = value
                filled_parents.append(last_parent)
            headers: list[str] = []
            for col_idx, parent in enumerate(filled_parents):
                child = next_values[col_idx] if col_idx < len(next_values) else ""
                if use_child_row and child:
                    if parent and parent.lower() != child.lower():
                        headers.append(f"{parent} {child}")
                    else:
                        headers.append(child)
                else:
                    headers.append(parent or child)
            data_start = int(idx) + (2 if use_child_row else 1)
            flattened = probe_frame.iloc[data_start:].copy()
            flattened.columns = unique_headers(headers)
            return flattened
        return None

    df = spreadsheet_frame()
    header_words = re.compile(r"date|type|particular|debit|credit|balance|party|supplier|customer|vendor|ledger|amount|total|cgst|sgst|igst|cess|central|state|integrated|trade|legal|narration|description|remarks|voucher|invoice|bill|rate|taxable|tax", re.I)
    recognized = sum(1 for column in df.columns if header_words.search(str(column)))
    flattened_df = flattened_header_frame(probe)
    if flattened_df is not None and (recognized < 2 or len(flattened_df.columns) >= len(df.columns)):
        df = flattened_df
    elif recognized < 2:
        for idx, row in probe.head(15).iterrows():
            values = [str(value).strip() for value in row.tolist()]
            if sum(1 for value in values if header_words.search(value)) >= 2:
                df = probe.iloc[idx + 1:].copy()
                df.columns = unique_headers(values)
                break
    df = df.dropna(how="all")
    entries: list[Entry] = []
    for _, row in df.iterrows():
        row_dict = {str(key).strip(): value for key, value in row.dropna().to_dict().items() if str(key).strip()}
        lower = {key.lower(): key for key in row_dict}

        def pick(names: Iterable[str], exclude: Iterable[str] = ()) -> object:
            excluded = tuple(term.lower() for term in exclude)
            for name in names:
                for key_lower, original in lower.items():
                    if name in key_lower and not any(term in key_lower for term in excluded):
                        return row_dict.get(original)
            return ""

        def pick_ledger(names: Iterable[str]) -> str:
            for name in names:
                for key_lower, original in lower.items():
                    if name not in key_lower:
                        continue
                    if any(term in key_lower for term in ("gst", "gstin", "uin", "pan", "tin", "bill", "invoice", "hsn", "sac", "state", "rate", "period", "source", "irn", "number", "no.")):
                        continue
                    ledger = usable_ledger_name(row_dict.get(original))
                    if ledger:
                        return ledger
            return ""

        def pick_money(names: Iterable[str], exclude: Iterable[str] = ()) -> float:
            value = pick(names, exclude)
            return money(value)

        def pick_tax(names: Iterable[str]) -> float:
            amount_words = ("amount", "amt", "tax", "value")
            for name in names:
                for key_lower, original in lower.items():
                    is_rate_column = bool(re.search(r"\brate\b|%|\bpercent\b|\beligible\b|\bavailable\b", key_lower))
                    if name in key_lower and any(word in key_lower for word in amount_words) and not is_rate_column:
                        amount = money(row_dict.get(original))
                        if amount:
                            return amount
            for name in names:
                for key_lower, original in lower.items():
                    is_rate_column = bool(re.search(r"\brate\b|%|\bpercent\b|\beligible\b|\bavailable\b", key_lower))
                    if name in key_lower and not is_rate_column:
                        amount = money(row_dict.get(original))
                        if amount:
                            return amount
            return 0.0

        def row_rate_notes() -> list[str]:
            notes: list[str] = []
            seen: set[str] = set()
            for key_lower, original in lower.items():
                if not re.search(r"\brate\b|%|percent", key_lower):
                    continue
                if any(term in key_lower for term in ("interest", "exchange")):
                    continue
                value = clean_cell(row_dict.get(original))
                if not value:
                    continue
                label = re.sub(r"\s+", " ", original).strip(" -:|")
                note = f"{label}: {value}"
                if note.lower() not in seen:
                    seen.add(note.lower())
                    notes.append(note)
            return notes

        def extra_charge_ledger(column_name: str, is_sale_row: bool) -> str:
            key = column_name.lower()
            if "cess" in key:
                return "Output Cess" if is_sale_row else "Input Cess"
            if re.search(r"\btcs\b|tax collected", key):
                return "Output TCS" if is_sale_row else "Input TCS"
            if re.search(r"\btds\b|tax deducted", key):
                return "TDS"
            if "vat" in key:
                return "Output VAT" if is_sale_row else "Input VAT"
            if "freight" in key or "fright" in key:
                return "Freight"
            if "round" in key or "r/off" in key or "roff" in key:
                return "Round Off"
            if "loading" in key or "cutting" in key:
                return "Loading & Cutting Charges"
            return normalize_charge_ledger(column_name)

        def extra_charge_lines(is_sale_row: bool) -> list[dict]:
            skip_terms = (
                "gstin", "date", "number", "no.", "invoice type", "bill type", "voucher type",
                "party", "supplier", "customer", "vendor", "ledger", "name", "narration",
                "description", "remarks", "particular", "hsn", "sac", "quantity", "qty",
                "rate", "%", "percent", "taxable value", "taxable amount", "basic amount",
                "sub total", "subtotal", "invoice value", "total amount", "grand total",
                "net amount", "bill amount", "cgst", "sgst", "igst", "central tax",
                "state tax", "state/ut tax", "utgst", "integrated tax",
            )
            include_terms = (
                "cess", "tcs", "tds", "vat", "freight", "fright", "loading", "cutting",
                "round", "r/off", "roff", "packing", "handling", "transport", "courier",
                "insurance", "labour", "labor", "commission", "discount", "less", "charge",
                "charges", "expense", "expenses", "other tax", "tax collected", "tax deducted",
            )
            lines: list[dict] = []
            for key_lower, original in lower.items():
                if not any(term in key_lower for term in include_terms):
                    continue
                if any(term in key_lower for term in skip_terms) and not any(term in key_lower for term in ("cess", "tcs", "tds", "vat", "freight", "fright", "loading", "cutting", "round", "r/off", "roff", "discount", "less", "charge", "charges")):
                    continue
                amount_value = money(row_dict.get(original))
                if not amount_value:
                    continue
                raw_text = clean_cell(row_dict.get(original))
                if re.search(r"discount|less|round", key_lower) and "-" not in raw_text and "(" not in raw_text:
                    amount_value = -abs(amount_value)
                ledger = extra_charge_ledger(original, is_sale_row)
                if ledger:
                    lines.append({"ledger": ledger, "hsn": "", "amount": amount_value})
            return lines

        date = normalize_date(pick(["invoice date", "bill date", "voucher date", "note date", "document date", "date"]))
        party = pick_ledger([
            "party ledger",
            "supplier ledger",
            "vendor ledger",
            "customer ledger",
            "party name",
            "supplier name",
            "vendor name",
            "customer name",
            "trade/legal name",
            "trade name",
            "legal name",
            "company name",
            "name of supplier",
            "name of vendor",
            "name of customer",
            "party",
            "supplier",
            "customer",
            "vendor",
            "name",
        ]) or DEFAULT_SUSPENSE_LEDGER
        row_entry_type = str(pick(["entry type", "voucher type", "note type", "type"])).strip().lower() or entry_type
        row_type_key = re.sub(r"[\s_-]+", " ", row_entry_type)
        default_voucher_type = bill_entry_ledgers(entry_type, party)[0]
        if default_voucher_type == "Purchase" and "credit note" in row_type_key:
            voucher_type, debit_ledger, credit_ledger = "Debit Note", party, "Purchase Accounts"
        else:
            voucher_type, debit_ledger, credit_ledger = bill_entry_ledgers(row_entry_type, party)
        is_sale_row = bill_uses_output_tax(voucher_type, debit_ledger, credit_ledger)
        amount = pick_money(
            ["taxable value", "taxable amount", "basic amount", "sub total"],
            ["total", "cgst", "sgst", "igst", "cess", "rate", "%"],
        )
        if not amount:
            amount = pick_money(
                ["amount"],
                ["total", "tax", "cgst", "sgst", "igst", "cess", "rate", "%"],
            )
        cgst_amount = pick_tax(["cgst", "central tax", "central gst"])
        sgst_amount = pick_tax(["sgst", "state/ut tax", "state tax", "utgst", "state gst"])
        igst_amount = pick_tax(["igst", "integrated tax", "integrated gst"])
        if not (cgst_amount or sgst_amount or igst_amount):
            gst_guess = pick_money(["gst amount", "tax amount", "tax"], ["rate", "%", "taxable"])
            if gst_guess:
                cgst_amount = round(gst_guess / 2, 2)
                sgst_amount = round(gst_guess - cgst_amount, 2)
        gst_amount = round(cgst_amount + sgst_amount + igst_amount, 2)
        charge_lines = extra_charge_lines(is_sale_row)
        charge_total = round(sum(float(charge.get("amount", 0) or 0) for charge in charge_lines), 2)
        total_amount = pick_money(
            ["total amount", "grand total", "invoice value", "note value", "document value", "net amount", "bill amount", "total"],
            ["taxable", "tax amount", "cgst", "sgst", "igst"],
        )
        if not total_amount:
            total_amount = round(amount + gst_amount + charge_total, 2) if (gst_amount or charge_total) else amount
        if not amount:
            amount = round(total_amount - gst_amount - charge_total, 2) if (gst_amount or charge_total) else total_amount
        invoice_no = clean_cell(pick([
            "invoice number",
            "invoice no",
            "invoice #",
            "bill number",
            "bill no",
            "bill #",
            "voucher number",
            "voucher no",
            "note number",
            "note no",
            "document number",
            "document no",
        ]))
        party_gstin = clean_cell(pick([
            "gstin of supplier",
            "supplier gstin",
            "party gstin",
            "customer gstin",
            "vendor gstin",
            "gstin/uin",
            "gstin",
        ])).upper()
        narration = str(pick(["narration", "description", "remarks", "particular"])).strip() or f"Imported from {path.name}"
        if invoice_no and not re.search(r"\b(?:bill|invoice)\s*(?:no|number)?\b", narration, re.I):
            narration = f"Invoice No. {invoice_no} | {narration}"
        rate_notes = row_rate_notes()
        if rate_notes:
            narration = f"{narration} | " + " | ".join(rate_notes)
        voucher_override = str(pick(["voucher type", "voucher"])).strip()
        debit_override = str(pick(["debit ledger", "debit account", "dr ledger", "dr account"])).strip()
        credit_override = str(pick(["credit ledger", "credit account", "cr ledger", "cr account"])).strip()
        if voucher_override:
            voucher_key = re.sub(r"[\s_-]+", " ", voucher_override.lower())
            recognized_types = {
                "purchase", "purchase bill", "sale", "sales", "sale bill", "sales bill",
                "debit note", "purchase return", "credit note", "sale return", "sales return",
                "expense", "asset",
            }
            purchase_credit_note = (
                voucher_type == "Debit Note"
                and default_voucher_type == "Purchase"
                and "credit note" in voucher_key
            )
            if voucher_key in recognized_types and not purchase_credit_note:
                voucher_type, debit_ledger, credit_ledger = bill_entry_ledgers(voucher_override, party)
            elif not purchase_credit_note:
                voucher_type = voucher_override
        if debit_override:
            debit_ledger = debit_override
        if usable_ledger_name(credit_override):
            credit_ledger = credit_override
        entries.append(Entry(
            source_file=path.name,
            source_kind="Bill",
            voucher_type=voucher_type,
            date=date,
            party_ledger=party,
            debit_ledger=debit_ledger,
            credit_ledger=credit_ledger,
            amount=amount,
            narration=narration[:220],
            confidence="Medium" if date and total_amount else "Low",
            needs_review="No" if date and total_amount else "Yes",
            cgst_amount=cgst_amount,
            sgst_amount=sgst_amount,
            igst_amount=igst_amount,
            total_amount=total_amount,
            charge_lines=charge_lines,
            voucher_number=invoice_no[:80],
            party_gstin=party_gstin[:15] if GSTIN_RE.fullmatch(party_gstin) else "",
        ))
    entries = [entry for entry in entries if entry.amount > 0 or entry.date or entry.narration]
    entries = consolidate_invoice_entries(entries)
    return entries, {
        "file": path.name,
        "kind": "bill_table",
        "entry_type": entry_type,
        "rows": len(entries),
        "source_rows": len(entries),
        "source_total": round(sum(bill_accounting_sign(entry) * (entry.total_amount or entry.amount) for entry in entries), 2),
        "generated_total": round(sum(bill_accounting_sign(entry) * (entry.total_amount or entry.amount) for entry in entries), 2),
        "columns": list(df.columns),
    }


def extract_ledger_register_text(path: Path, text: str, entry_type: str = "purchase") -> tuple[list[Entry], dict] | None:
    lines = [re.sub(r"\s+", " ", line).strip() for line in text.splitlines()]
    lines = [line for line in lines if line]
    header_text = " ".join(lines[:30]).lower()
    if not all(word in header_text for word in ("date", "particular")):
        return None
    if not any(word in header_text for word in ("debit", "credit", "balance")):
        return None

    date_rows: list[tuple[int, int, str]] = []
    for line in lines[:80]:
        match = re.match(r"^(\d{1,2})[/-](\d{1,2})[/-](\d{2,4})\b", line)
        if match:
            date_rows.append((int(match.group(1)), int(match.group(2)), match.group(3)))
    period_start, period_end = extract_report_period(" ".join(lines[:40]))
    month_first_dates = choose_month_first_dates(date_rows, period_start, period_end)

    def parse_register_date(raw: str) -> str:
        if re.fullmatch(r"(\d{1,2})[/-](\d{1,2})[/-](\d{2,4})", raw):
            parsed = normalize_numeric_date_text(raw, month_first=month_first_dates)
            if parsed:
                return parsed
        return normalize_date(raw)

    def party_from_particulars(particulars: str) -> str:
        clean = re.sub(r"\s+", " ", particulars).strip()
        match = re.search(r"\b(?:bill|invoice)\s*no\.?\s*[:#-]?\s*\S+\s+(.+)$", clean, re.I)
        if match:
            clean = match.group(1).strip()
        clean = re.sub(r"^\S*[/\\-]?\d+\S*\s+", "", clean).strip()
        if not clean or GSTIN_RE.fullmatch(clean.upper()) or AMOUNT_RE.search(clean):
            return DEFAULT_SUSPENSE_LEDGER
        return clean[:80]

    entries: list[Entry] = []
    row_re = re.compile(r"^(\d{1,2}[/-]\d{1,2}[/-]\d{2,4})\s+(\w+)\s+(.+?)\s+((?:\d{1,3}(?:,\d{2,3})+|\d+)(?:\.\d{1,2})?)(?:\s+((?:\d{1,3}(?:,\d{2,3})+|\d+)(?:\.\d{1,2})?)){0,2}\s*$")
    for line in lines:
        if re.search(r"\b(opening|closing)\s+balance\b", line, re.I):
            continue
        match = row_re.match(line)
        if not match:
            continue
        raw_date, raw_type, particulars, first_amount = match.group(1), match.group(2), match.group(3), match.group(4)
        date = parse_register_date(raw_date)
        amount = money(first_amount)
        if not date or not amount:
            continue
        row_type = raw_type.lower()
        party = party_from_particulars(particulars)
        if "sale" in row_type:
            voucher_type = "Sales"
            debit_ledger = party
            credit_ledger = "Sales Accounts"
        elif "purchase" in row_type:
            voucher_type = "Purchase"
            debit_ledger = "Purchase Accounts"
            credit_ledger = party
        else:
            voucher_type, debit_ledger, credit_ledger = bill_entry_ledgers(entry_type, party)
        entries.append(Entry(
            source_file=path.name,
            source_kind="Bill",
            voucher_type=voucher_type,
            date=date,
            party_ledger=party,
            debit_ledger=debit_ledger,
            credit_ledger=credit_ledger,
            amount=amount,
            narration=particulars[:220] or f"Imported from {path.name}",
            confidence="Low" if party == DEFAULT_SUSPENSE_LEDGER else "Medium",
            needs_review="Yes" if party == DEFAULT_SUSPENSE_LEDGER else "No",
            total_amount=amount,
        ))

    if not entries:
        return None
    return entries, {
        "file": path.name,
        "kind": "ledger_register_bill_text",
        "entry_type": entry_type,
        "rows": len(entries),
        "preview": text[:1000],
    }


def convert_xls_to_xlsx(path: Path) -> Path | None:
    excel_candidates = [
        Path(r"C:\Program Files\Microsoft Office\root\Office16\EXCEL.EXE"),
        Path(r"C:\Program Files (x86)\Microsoft Office\root\Office16\EXCEL.EXE"),
    ]
    if not any(candidate.exists() for candidate in excel_candidates):
        return None
    output = TMP_DIR / f"{path.stem}_{uuid.uuid4().hex}.xlsx"

    def ps_quote(value: str) -> str:
        return "'" + value.replace("'", "''") + "'"

    script = f"""
$src = {ps_quote(str(path.resolve()))}
$dst = {ps_quote(str(output.resolve()))}
$excel = New-Object -ComObject Excel.Application
$excel.Visible = $false
$excel.DisplayAlerts = $false
try {{
  $workbook = $excel.Workbooks.Open($src)
  $workbook.SaveAs($dst, 51)
  $workbook.Close($false)
}} finally {{
  $excel.Quit()
  [System.Runtime.InteropServices.Marshal]::ReleaseComObject($excel) | Out-Null
}}
"""
    try:
        subprocess.run(
            ["powershell", "-NoProfile", "-ExecutionPolicy", "Bypass", "-Command", script],
            check=True,
            timeout=90,
            capture_output=True,
            text=True,
        )
    except Exception:
        return None
    return output if output.exists() else None


def process_bill_file(path: Path, entry_type: str = "purchase", pdf_password: str = "") -> tuple[list[Entry], dict]:
    suffix = path.suffix.lower()
    if suffix in {".pdf", ".txt", ".jpg", ".jpeg", ".png", ".bmp", ".tif", ".tiff", ".webp"}:
        text = extract_text_file(path, pdf_password)
        if is_bank_statement_text(text):
            return parse_bank_statement_text(path, text, infer_bank_ledger_name(text))
        ledger_register = extract_ledger_register_text(path, text, entry_type)
        if ledger_register is not None:
            return ledger_register
        bill_texts = split_bill_texts(text)
        entries = [
            entry_from_bill_text(
                path,
                bill_text,
                entry_type,
                source_name=path.name if len(bill_texts) == 1 else f"{path.name} / Bill {index + 1}",
            )
            for index, bill_text in enumerate(bill_texts)
        ]
        return entries, {
            "file": path.name,
            "kind": "bill_text",
            "entry_type": entry_type,
            "chars": len(text),
            "bills_detected": len(entries),
            "preview": text[:1000],
        }
    if suffix == ".xls":
        converted = convert_xls_to_xlsx(path)
        if converted:
            entries, raw = extract_bill_spreadsheet(converted, entry_type)
            raw["file"] = path.name
            raw["converted_from"] = ".xls"
            raw["converted_to"] = converted.name
            return entries, raw
    if suffix in {".csv", ".xlsx", ".xls"}:
        entries, raw = extract_bill_spreadsheet(path, entry_type)
        return entries, raw
    return [Entry(path.name, "Unsupported", "Journal", "", DEFAULT_SUSPENSE_LEDGER, DEFAULT_SUSPENSE_LEDGER, DEFAULT_SUSPENSE_LEDGER, 0, "Unsupported bill file type", "Low", "Yes")], {"file": path.name, "kind": "unsupported_bill"}


def process_manual_bill_file(path: Path, entry_type: str = "purchase") -> tuple[list[Entry], dict]:
    if path.suffix.lower() not in {".csv", ".xlsx", ".xls"}:
        return [Entry(path.name, "Unsupported", "Journal", "", DEFAULT_SUSPENSE_LEDGER, DEFAULT_SUSPENSE_LEDGER, DEFAULT_SUSPENSE_LEDGER, 0, "Manual bill upload accepts only CSV, XLSX, or XLS files.", "Low", "Yes")], {"file": path.name, "kind": "unsupported_manual_bill"}
    return process_bill_file(path, entry_type)


def process_generated_bill_file(path: Path, entry_type: str = "purchase", pdf_password: str = "") -> tuple[list[Entry], dict]:
    if path.suffix.lower() in {".csv", ".xlsx", ".xls"}:
        return process_bill_file(path, entry_type, pdf_password)
    return process_bill_file(path, entry_type, pdf_password)


def extract_cash_spreadsheet(path: Path, undated_receipts_date: str = "") -> tuple[list[Entry], dict]:
    source_path = path
    if path.suffix.lower() == ".xls":
        converted = convert_xls_to_xlsx(path)
        if converted is not None:
            source_path = converted

    if source_path.suffix.lower() == ".csv":
        sheets = [("CSV", pd.read_csv(source_path, header=None, dtype=object))]
    else:
        workbook = pd.ExcelFile(source_path)
        sheets = [
            (str(sheet_name), pd.read_excel(source_path, sheet_name=sheet_name, header=None, dtype=object))
            for sheet_name in workbook.sheet_names
        ]

    def clean(value: object) -> str:
        if value is None:
            return ""
        text = str(value).strip()
        return "" if text.lower() in {"", "nan", "nat", "none"} else text

    def header_key(value: object) -> str:
        return re.sub(r"[^a-z0-9]+", " ", clean(value).lower()).strip()

    aliases = {
        "date": {"date", "voucher date", "transaction date", "cash date"},
        "amount": {"cash amount", "amount", "transaction amount", "paid amount", "received amount", "value"},
        "debit": {"debit", "debit amount", "dr", "withdrawal"},
        "credit": {"credit", "credit amount", "cr", "deposit"},
        "party": {"party name", "party", "party ledger", "ledger name", "account name", "name"},
        "party_head": {"party head", "party group", "ledger group", "under"},
        "type": {"type", "voucher type", "transaction type", "cash type", "dr cr", "debit credit"},
        "narration": {"narration", "description", "remarks", "particulars", "details"},
    }

    fallback_date = normalize_date(undated_receipts_date)
    entries: list[Entry] = []
    skipped_rows = 0
    sheet_summaries: list[dict] = []
    for sheet_name, probe in sheets:
        sheet_key = header_key(sheet_name)
        if re.search(r"\bbank\b", sheet_key):
            sheet_summaries.append({"sheet": sheet_name, "status": "skipped_bank_sheet", "rows": 0})
            continue
        receipt_sheet = bool(re.search(r"\b(receipt|receipts|reciept|reciepts)\b", sheet_key))
        payment_sheet = bool(re.search(r"\b(cash|payment|payments)\b", sheet_key))
        header_index = -1
        column_indices: dict[str, int] = {}
        for row_index, row in probe.head(30).iterrows():
            found: dict[str, int] = {}
            for column_index, value in enumerate(row.tolist()):
                key = header_key(value)
                for field_name, field_aliases in aliases.items():
                    if key in field_aliases and field_name not in found:
                        found[field_name] = column_index
            has_amount = any(field in found for field in ("amount", "debit", "credit"))
            if "party" in found and has_amount and ("date" in found or receipt_sheet):
                header_index = int(row_index)
                column_indices = found
                break

        data_start = header_index + 1
        if header_index < 0 and receipt_sheet:
            nonempty_columns = [
                column_index
                for column_index in range(probe.shape[1])
                if probe.iloc[:, column_index].notna().any()
            ]
            if len(nonempty_columns) >= 2:
                party_index = max(
                    nonempty_columns,
                    key=lambda index: sum(bool(clean(value)) and money(value) == 0 for value in probe.iloc[:, index]),
                )
                amount_candidates = [index for index in nonempty_columns if index != party_index]
                amount_index = max(
                    amount_candidates,
                    key=lambda index: sum(money(value) > 0 for value in probe.iloc[:, index]),
                )
                column_indices = {"party": party_index, "amount": amount_index}
                data_start = 0
        if "party" not in column_indices or not any(field in column_indices for field in ("amount", "debit", "credit")):
            sheet_summaries.append({"sheet": sheet_name, "status": "unrecognized", "rows": 0})
            continue

        sheet_entry_count = 0
        for _, row in probe.iloc[data_start:].iterrows():
            cells = row.tolist()

            def cell(field_name: str) -> object:
                index = column_indices.get(field_name)
                return cells[index] if index is not None and index < len(cells) else ""

            date = normalize_date(cell("date")) or (fallback_date if receipt_sheet else "")
            amount_value = money(cell("amount"))
            debit_amount = money(cell("debit"))
            credit_amount = money(cell("credit"))
            amount = amount_value or debit_amount or credit_amount
            party = clean(cell("party"))
            if not date and not amount and not party:
                continue
            if not amount or not party:
                skipped_rows += 1
                continue

            row_type = header_key(cell("type"))
            if re.search(r"\b(receipt|received|credit|cr|deposit|inflow)\b", row_type):
                voucher_type = "Receipt"
            elif re.search(r"\b(payment|paid|debit|dr|withdrawal|outflow)\b", row_type):
                voucher_type = "Payment"
            elif debit_amount and not credit_amount:
                voucher_type = "Receipt"
            elif credit_amount and not debit_amount:
                voucher_type = "Payment"
            elif receipt_sheet:
                voucher_type = "Receipt"
            elif payment_sheet:
                voucher_type = "Payment"
            else:
                voucher_type = "Payment"
            debit_ledger = "Cash" if voucher_type == "Receipt" else party
            credit_ledger = party if voucher_type == "Receipt" else "Cash"
            narration = clean(cell("narration")) or f"Cash {voucher_type.lower()} - {party}"
            needs_review = "No" if date else "Yes"
            entries.append(Entry(
                source_file=f"{path.name} / {sheet_name}",
                source_kind="Cash",
                voucher_type=voucher_type,
                date=date,
                party_ledger=party,
                debit_ledger=debit_ledger,
                credit_ledger=credit_ledger,
                amount=amount,
                narration=narration[:220],
                confidence="High" if date else "Low",
                needs_review=needs_review,
                party_head=clean(cell("party_head")),
            ))
            sheet_entry_count += 1
        sheet_summaries.append({
            "sheet": sheet_name,
            "status": "parsed",
            "rows": sheet_entry_count,
            "voucher_type": "Receipt" if receipt_sheet else "Payment" if payment_sheet else "Auto",
        })

    if not entries:
        raise ValueError("No cash payment or receipt rows were found in the workbook.")
    undated_rows = sum(not normalize_date(entry.date) for entry in entries)
    return entries, {
        "file": path.name,
        "kind": "cash_workbook",
        "rows": len(entries),
        "source_rows": len(entries),
        "source_total": round(sum(entry.amount for entry in entries), 2),
        "skipped_incomplete_rows": skipped_rows,
        "payments": sum(entry.voucher_type == "Payment" for entry in entries),
        "receipts": sum(entry.voucher_type == "Receipt" for entry in entries),
        "undated_rows": undated_rows,
        "undated_receipts_date": fallback_date,
        "sheets": sheet_summaries,
    }


def filter_cash_entries_by_date(
    entries: list[Entry],
    from_date: str = "",
    to_date: str = "",
) -> tuple[list[Entry], int, int]:
    start = normalize_date(from_date)
    end = normalize_date(to_date)
    if start and end and start > end:
        raise ValueError("From date cannot be later than To date.")
    if not start and not end:
        return list(entries), 0, 0

    filtered: list[Entry] = []
    undated_excluded = 0
    for entry in entries:
        entry_date = normalize_date(entry.date)
        if not entry_date:
            undated_excluded += 1
            continue
        if start and entry_date < start:
            continue
        if end and entry_date > end:
            continue
        filtered.append(entry)
    return filtered, len(entries) - len(filtered), undated_excluded


def process_file(path: Path, bank_ledger_override: str = "", pdf_password: str = "") -> tuple[list[Entry], dict]:
    suffix = path.suffix.lower()
    if suffix in {".csv", ".xlsx", ".xls"}:
        return extract_spreadsheet(path, bank_ledger_override)
    if suffix in {".pdf", ".txt"}:
        text = extract_text_file(path, pdf_password)
        if is_bank_statement_text(text):
            return parse_bank_statement_text(path, text, bank_ledger_override)
        generic_entries, generic_raw = parse_generic_bank_statement_text(path, text, bank_ledger_override)
        if len(generic_entries) >= 2:
            return generic_entries, generic_raw
        return [entry_from_bill_text(path, text)], {"file": path.name, "kind": "text", "chars": len(text), "preview": text[:1000]}
    return [Entry(path.name, "Unsupported", "Journal", "", "Unknown Party", "Suspense", "Suspense", 0, "Unsupported file type", "Low", "Yes")], {"file": path.name, "kind": "unsupported"}


def tally_date(date_text: str) -> str:
    return date_text if re.fullmatch(r"\d{8}", date_text or "") else datetime.now().strftime("%Y%m%d")


def voucher_guid(entry: Entry) -> str:
    key = "|".join([
        "tallyprime-entry-prep-v2",
        entry.voucher_type,
        entry.date,
        entry.debit_ledger,
        entry.credit_ledger,
        f"{entry.amount:.2f}",
        f"{entry.cgst_amount:.2f}",
        f"{entry.sgst_amount:.2f}",
        f"{entry.igst_amount:.2f}",
        f"{entry.total_amount:.2f}",
        json.dumps(entry.inventory_items, sort_keys=True),
        json.dumps(entry.charge_lines, sort_keys=True),
        entry.voucher_number,
        entry.narration,
    ])
    return hashlib.md5(key.encode("utf-8")).hexdigest()


def voucher_amount(entry: Entry) -> float:
    return entry.total_amount if entry.source_kind == "Bill" and entry.total_amount else entry.amount


def bill_accounting_sign(entry: Entry) -> int:
    return -1 if entry.voucher_type in {"Debit Note", "Credit Note", "Purchase Return", "Sales Return"} else 1


def bill_component_total(entry: Entry) -> float:
    item_total = round(sum(float(item.get("amount", 0) or 0) for item in entry.inventory_items), 2)
    base_amount = item_total or entry.amount
    charge_total = sum(float(charge.get("amount", 0) or 0) for charge in entry.charge_lines)
    return round(base_amount + entry.cgst_amount + entry.sgst_amount + entry.igst_amount + charge_total, 2)


def bill_rounding_adjustment(entry: Entry) -> float:
    document_total = voucher_amount(entry)
    return round(document_total - bill_component_total(entry), 2) if document_total else 0.0


def signed_tally_amount(amount: float) -> str:
    return f"{amount:.2f}"


def export_entry(entry: Entry) -> Entry:
    if entry.source_kind == "Bank Statement":
        voucher_type = entry.voucher_type
        party_ledger = (entry.party_ledger or DEFAULT_SUSPENSE_LEDGER).strip() or DEFAULT_SUSPENSE_LEDGER
        debit_clean = (entry.debit_ledger or "").strip()
        credit_clean = (entry.credit_ledger or "").strip()
        bank_ledger = ""
        for candidate in (debit_clean, credit_clean):
            if candidate and candidate.lower() not in {DEFAULT_SUSPENSE_LEDGER.lower(), party_ledger.lower()}:
                bank_ledger = candidate
                break
        if not bank_ledger:
            bank_ledger = current_bank_ledger()
        if MATCH_BANK_STATEMENT_COLUMNS:
            debit_ledger = bank_ledger if entry.voucher_type == "Payment" else party_ledger
            credit_ledger = party_ledger if entry.voucher_type == "Payment" else bank_ledger
        else:
            debit_ledger = bank_ledger if entry.voucher_type == "Receipt" else party_ledger
            credit_ledger = party_ledger if entry.voucher_type == "Receipt" else bank_ledger
    else:
        voucher_type = entry.voucher_type
        debit_ledger = entry.debit_ledger
        credit_ledger = entry.credit_ledger
        party_ledger = (entry.party_ledger or DEFAULT_SUSPENSE_LEDGER).strip() or DEFAULT_SUSPENSE_LEDGER
    return Entry(
        source_file=entry.source_file,
        source_kind=entry.source_kind,
        voucher_type=voucher_type,
        date=entry.date,
        party_ledger=party_ledger,
        debit_ledger=debit_ledger,
        credit_ledger=credit_ledger,
        amount=entry.amount,
        narration=entry.narration,
        confidence=entry.confidence,
        needs_review=entry.needs_review,
        cgst_amount=entry.cgst_amount,
        sgst_amount=entry.sgst_amount,
        igst_amount=entry.igst_amount,
        total_amount=entry.total_amount,
        inventory_items=list(entry.inventory_items or []),
        charge_lines=list(entry.charge_lines or []),
        voucher_number=(bill_number_from_entry(entry) if entry.source_kind == "Bill" else (entry.voucher_number or "")).strip(),
        party_gstin=(entry.party_gstin or "").strip().upper(),
        party_head=entry.party_head,
    )


def item_unit(item: dict) -> str:
    raw = str(item.get("unit", "")).strip()
    key = re.sub(r"[^a-z0-9]", "", raw.lower())
    if key in {"kg", "kgs", "kgm", "kgram", "kilogram", "kilograms"}:
        return "KGS"
    if key in {"pc", "pcs", "piece", "pieces", "nos", "no", "number", "numbers"}:
        return "NOS"
    if key in {"box", "boxes"}:
        return "BOXES"
    return raw.upper() if raw else "NOS"


def item_quantity(item: dict) -> float:
    return float(str(item.get("quantity", "") or "0").replace(",", "") or 0)


def bill_tally_party(entry: Entry) -> str:
    party = (entry.party_ledger or DEFAULT_SUSPENSE_LEDGER).strip() or DEFAULT_SUSPENSE_LEDGER
    if party.lower() == DEFAULT_SUSPENSE_LEDGER.lower():
        is_customer = bill_uses_output_tax(entry.voucher_type, entry.debit_ledger, entry.credit_ledger)
        return "Suspense Customer" if is_customer else "Suspense Supplier"
    return party


def inventory_line_xml(entry: Entry, item: dict) -> str:
    name = xml_text(str(item.get("name", "")).strip() or "Unknown Item")
    amount = float(item.get("amount", 0) or 0)
    unit = xml_text(item_unit(item))
    qty = item_quantity(item)
    rate = float(item.get("rate", 0) or 0)
    is_outward = entry.voucher_type in {"Sales", "Debit Note"}
    is_deemed_positive = "No" if is_outward else "Yes"
    amount_value = amount if is_outward else -amount
    qty_value = -qty if is_outward else qty
    qty_xml = f"""
      <ACTUALQTY>{qty_value:.4f} {unit}</ACTUALQTY>
      <BILLEDQTY>{qty_value:.4f} {unit}</BILLEDQTY>""" if qty else ""
    rate_xml = f"\n      <RATE>{rate:.2f}/{unit}</RATE>" if rate else ""
    allocation_ledger = entry.credit_ledger if entry.voucher_type in {"Sales", "Debit Note"} else entry.debit_ledger
    return f"""
    <ALLINVENTORYENTRIES.LIST>
      <STOCKITEMNAME>{name}</STOCKITEMNAME>
      <ISDEEMEDPOSITIVE>{is_deemed_positive}</ISDEEMEDPOSITIVE>{qty_xml}{rate_xml}
      <AMOUNT>{amount_value:.2f}</AMOUNT>
      <ACCOUNTINGALLOCATIONS.LIST>
        <LEDGERNAME>{xml_text(allocation_ledger)}</LEDGERNAME>
        <ISDEEMEDPOSITIVE>{is_deemed_positive}</ISDEEMEDPOSITIVE>
        <AMOUNT>{amount_value:.2f}</AMOUNT>
      </ACCOUNTINGALLOCATIONS.LIST>
    </ALLINVENTORYENTRIES.LIST>""".rstrip()


def ledger_entry_xml(ledger: str, amount: float) -> str:
    is_deemed_positive = "Yes" if amount < 0 else "No"
    return f"""
    <ALLLEDGERENTRIES.LIST>
      <LEDGERNAME>{xml_text(ledger)}</LEDGERNAME>
      <ISDEEMEDPOSITIVE>{is_deemed_positive}</ISDEEMEDPOSITIVE>
      <AMOUNT>{amount:.2f}</AMOUNT>
    </ALLLEDGERENTRIES.LIST>""".rstrip()


def accounting_ledger_entry_xml(ledger: str, amount: float, is_party: bool = False, bill_ref: str = "") -> str:
    is_deemed_positive = "Yes" if amount < 0 else "No"
    party_xml = "\n      <ISPARTYLEDGER>Yes</ISPARTYLEDGER>" if is_party else "\n      <ISPARTYLEDGER>No</ISPARTYLEDGER>"
    bill_xml = ""
    if is_party and bill_ref:
        bill_xml = f"""
      <BILLALLOCATIONS.LIST>
        <NAME>{xml_text(bill_ref)}</NAME>
        <BILLTYPE>New Ref</BILLTYPE>
        <AMOUNT>{amount:.2f}</AMOUNT>
      </BILLALLOCATIONS.LIST>"""
    return f"""
    <ALLLEDGERENTRIES.LIST>
      <LEDGERNAME>{xml_text(ledger)}</LEDGERNAME>
      <LEDGERFROMITEM>No</LEDGERFROMITEM>
      <REMOVEZEROENTRIES>No</REMOVEZEROENTRIES>
      <ISDEEMEDPOSITIVE>{is_deemed_positive}</ISDEEMEDPOSITIVE>
      <ISLASTDEEMEDPOSITIVE>{is_deemed_positive}</ISLASTDEEMEDPOSITIVE>{party_xml}
      <AMOUNT>{amount:.2f}</AMOUNT>
{bill_xml}
    </ALLLEDGERENTRIES.LIST>""".rstrip()


def bill_number_from_entry(entry: Entry) -> str:
    existing = (getattr(entry, "voucher_number", "") or "").strip()
    if existing:
        return existing[:80]
    text = entry.narration or ""
    patterns = [
        r"\bbill\s*no\.?\s*[:#-]?\s*([A-Za-z0-9][A-Za-z0-9/_-]*)",
        r"\binvoice\s*no\.?\s*[:#-]?\s*([A-Za-z0-9][A-Za-z0-9/_-]*)",
        r"\binv\.?\s*no\.?\s*[:#-]?\s*([A-Za-z0-9][A-Za-z0-9/_-]*)",
        r"\binvoice\s+([A-Za-z0-9][A-Za-z0-9/_-]*)(?:\s+GSTIN\b|$)",
    ]
    for pattern in patterns:
        match = re.search(pattern, text, re.IGNORECASE)
        if match:
            return match.group(1).strip()[:80]
    return ""


def bill_reference(entry: Entry) -> str:
    bill_no = bill_number_from_entry(entry)
    if bill_no:
        return bill_no
    match = re.search(r"\binvoice\s+(.+?)(?:\s+GSTIN\b|$)", entry.narration or "", re.IGNORECASE)
    if match:
        return match.group(1).strip()[:80]
    return hashlib.md5(voucher_guid(entry).encode("utf-8")).hexdigest()[:12].upper()


def bill_voucher_number(entry: Entry, run_id: str) -> str:
    key = f"{run_id}|{voucher_guid(entry)}"
    return "BILL-" + hashlib.md5(key.encode("utf-8")).hexdigest()[:12].upper()


def inventory_voucher_xml(entry: Entry, run_id: str = "") -> str:
    entry = export_entry(entry)
    voucher_no = bill_number_from_entry(entry) or bill_voucher_number(entry, run_id)
    voucher_type = entry.voucher_type
    narration = entry.narration
    party = bill_tally_party(entry)
    is_outward = voucher_type in {"Sales", "Debit Note"}
    uses_output_tax = bill_uses_output_tax(voucher_type, entry.debit_ledger, entry.credit_ledger)
    inventory_xml = "\n".join(inventory_line_xml(entry, item) for item in entry.inventory_items if float(item.get("amount", 0) or 0) > 0)
    party_amount = -voucher_amount(entry) if is_outward else voucher_amount(entry)
    party_xml = accounting_ledger_entry_xml(party, party_amount, is_party=True)
    ledger_parts: list[str] = []
    for charge in entry.charge_lines:
        ledger = str(charge.get("ledger", "")).strip()
        amount = float(charge.get("amount", 0) or 0)
        if ledger and amount:
            signed = abs(amount) if is_outward else -abs(amount)
            if amount < 0:
                signed = -signed
            ledger_parts.append(ledger_entry_xml(ledger, signed))
    if entry.cgst_amount:
        ledger_parts.append(ledger_entry_xml("Output CGST" if uses_output_tax else "Input CGST", entry.cgst_amount if is_outward else -entry.cgst_amount))
    if entry.sgst_amount:
        ledger_parts.append(ledger_entry_xml("Output SGST" if uses_output_tax else "Input SGST", entry.sgst_amount if is_outward else -entry.sgst_amount))
    if entry.igst_amount:
        ledger_parts.append(ledger_entry_xml("Output IGST" if uses_output_tax else "Input IGST", entry.igst_amount if is_outward else -entry.igst_amount))
    ledger_xml_body = "\n".join(ledger_parts)
    return f"""
<TALLYMESSAGE xmlns:UDF="TallyUDF">
  <VOUCHER VCHTYPE="{xml_attr(voucher_type)}" ACTION="Create" OBJVIEW="Invoice Voucher View">
    <DATE>{tally_date(entry.date)}</DATE>
    <EFFECTIVEDATE>{tally_date(entry.date)}</EFFECTIVEDATE>
    <VOUCHERTYPENAME>{xml_text(voucher_type)}</VOUCHERTYPENAME>
    <VOUCHERNUMBER>{xml_text(voucher_no)}</VOUCHERNUMBER>
    <REFERENCE>{xml_text(voucher_no)}</REFERENCE>
    <REFERENCEDATE>{tally_date(entry.date)}</REFERENCEDATE>
    <PARTYLEDGERNAME>{xml_text(party)}</PARTYLEDGERNAME>
    <PERSISTEDVIEW>Invoice Voucher View</PERSISTEDVIEW>
    <ISINVOICE>Yes</ISINVOICE>
    <NARRATION>{xml_text(narration)}</NARRATION>
{party_xml}
{inventory_xml}
{ledger_xml_body}
  </VOUCHER>
</TALLYMESSAGE>""".strip()


def accounting_bill_voucher_xml(entry: Entry, run_id: str = "") -> str:
    entry = export_entry(entry)
    party_name = (entry.party_ledger or DEFAULT_SUSPENSE_LEDGER).strip() or DEFAULT_SUSPENSE_LEDGER
    voucher_type = entry.voucher_type if entry.voucher_type in {"Sales", "Purchase", "Debit Note", "Credit Note"} else "Purchase"
    is_sale = voucher_type == "Sales"
    is_sales_return = voucher_type == "Credit Note"
    is_purchase_return = voucher_type == "Debit Note"
    uses_output_tax = bill_uses_output_tax(voucher_type, entry.debit_ledger, entry.credit_ledger)
    ref_name = bill_reference(entry)
    voucher_number = bill_number_from_entry(entry)
    voucher_number_xml = ""
    if voucher_number:
        voucher_number_xml = (
            f"\n    <VOUCHERNUMBER>{xml_text(voucher_number)}</VOUCHERNUMBER>"
            f"\n    <REFERENCE>{xml_text(voucher_number)}</REFERENCE>"
            f"\n    <REFERENCEDATE>{tally_date(entry.date)}</REFERENCEDATE>"
        )
    narration_parts = [entry.narration]
    for item in entry.inventory_items:
        item_bits = [
            str(item.get("name", "")).strip(),
            f"HSN {item.get('hsn', '')}".strip(),
            f"Qty {item.get('quantity', '')}".strip(),
            f"Rate {item.get('rate', '')}".strip(),
            f"Amount {float(item.get('amount', 0) or 0):.2f}",
        ]
        narration_parts.append(" | ".join(bit for bit in item_bits if bit and bit not in {"HSN", "Qty", "Rate"}))
    narration = " ; ".join(part for part in narration_parts if part).strip()[:900]
    item_total = round(sum(float(item.get("amount", 0) or 0) for item in entry.inventory_items), 2)
    tax_total = round(entry.cgst_amount + entry.sgst_amount + entry.igst_amount, 2)
    charge_total = round(sum(float(charge.get("amount", 0) or 0) for charge in entry.charge_lines), 2)
    if item_total:
        base_amount = item_total
    elif entry.amount:
        base_amount = entry.amount
    else:
        total_amount = voucher_amount(entry)
        base_amount = round(abs(total_amount) - abs(tax_total) - abs(charge_total), 2) if total_amount and tax_total else entry.amount
    calculated_total = round(abs(base_amount) + charge_total + abs(tax_total), 2)
    source_total = abs(voucher_amount(entry))
    total_amount = source_total or calculated_total
    rounding_adjustment = round(total_amount - calculated_total, 2)
    ledger_amounts: list[tuple[str, float, bool]] = []
    if is_sale:
        ledger_amounts.append((party_name, -abs(total_amount), True))
        ledger_amounts.append((entry.credit_ledger, abs(base_amount), False))
    elif is_sales_return:
        ledger_amounts.append((party_name, abs(total_amount), True))
        ledger_amounts.append((entry.debit_ledger or "Sales Accounts", -abs(base_amount), False))
    elif is_purchase_return:
        ledger_amounts.append((party_name, -abs(total_amount), True))
        ledger_amounts.append((entry.credit_ledger or "Purchase Accounts", abs(base_amount), False))
    else:
        ledger_amounts.append((party_name, abs(total_amount), True))
        ledger_amounts.append((entry.debit_ledger, -abs(base_amount), False))
    for charge in entry.charge_lines:
        ledger = str(charge.get("ledger", "")).strip()
        amount = float(charge.get("amount", 0) or 0)
        if ledger and amount:
            signed = abs(amount) if (is_sale or is_purchase_return) else -abs(amount)
            if amount < 0:
                signed = -signed
            ledger_amounts.append((ledger, signed, False))
    if abs(rounding_adjustment) >= 0.01:
        direction = 1 if (is_sale or is_purchase_return) else -1
        ledger_amounts.append(("Round Off", direction * rounding_adjustment, False))
    if entry.cgst_amount:
        ledger_amounts.append(("Output CGST" if uses_output_tax else "Input CGST", entry.cgst_amount if (is_sale or is_purchase_return) else -entry.cgst_amount, False))
    if entry.sgst_amount:
        ledger_amounts.append(("Output SGST" if uses_output_tax else "Input SGST", entry.sgst_amount if (is_sale or is_purchase_return) else -entry.sgst_amount, False))
    if entry.igst_amount:
        ledger_amounts.append(("Output IGST" if uses_output_tax else "Input IGST", entry.igst_amount if (is_sale or is_purchase_return) else -entry.igst_amount, False))
    ledger_xml_body = "\n".join(
        accounting_ledger_entry_xml(ledger, amount, is_party=is_party, bill_ref=ref_name if is_party else "")
        for ledger, amount, is_party in ledger_amounts
        if ledger and abs(amount) >= 0.01
    )
    return f"""
<TALLYMESSAGE xmlns:UDF="TallyUDF">
  <VOUCHER VCHTYPE="{xml_attr(voucher_type)}" ACTION="Create" OBJVIEW="Accounting Voucher View">
    <DATE>{tally_date(entry.date)}</DATE>
    <EFFECTIVEDATE>{tally_date(entry.date)}</EFFECTIVEDATE>
    <VOUCHERTYPENAME>{xml_text(voucher_type)}</VOUCHERTYPENAME>{voucher_number_xml}
    <PARTYLEDGERNAME>{xml_text(party_name)}</PARTYLEDGERNAME>
    <PARTYGSTIN>{xml_text(entry.party_gstin)}</PARTYGSTIN>
    <BASICBASEPARTYNAME>{xml_text(party_name)}</BASICBASEPARTYNAME>
    <PERSISTEDVIEW>Accounting Invoice View</PERSISTEDVIEW>
    <ISINVOICE>Yes</ISINVOICE>
    <NARRATION>{xml_text(narration)}</NARRATION>
{ledger_xml_body}
  </VOUCHER>
</TALLYMESSAGE>""".strip()


def voucher_xml(entry: Entry, run_id: str = "") -> str:
    entry = export_entry(entry)
    if entry.source_kind == "Bill":
        if entry.inventory_items:
            return inventory_voucher_xml(entry, run_id)
        return accounting_bill_voucher_xml(entry, run_id)
    guid = hashlib.md5(("voucher|" + run_id + "|" + voucher_guid(entry)).encode("utf-8")).hexdigest()
    voucher_type = entry.voucher_type
    narration = entry.narration
    amount_value = voucher_amount(entry)
    debit_amount = f"-{amount_value:.2f}"
    credit_amount = f"{amount_value:.2f}"
    return f"""
<TALLYMESSAGE xmlns:UDF="TallyUDF">
  <VOUCHER VCHTYPE="{html.escape(voucher_type)}" ACTION="Create" OBJVIEW="Accounting Voucher View">
    <DATE>{tally_date(entry.date)}</DATE>
    <GUID>{guid}</GUID>
    <VOUCHERTYPENAME>{html.escape(voucher_type)}</VOUCHERTYPENAME>
    <PARTYLEDGERNAME>{html.escape(entry.party_ledger or DEFAULT_SUSPENSE_LEDGER)}</PARTYLEDGERNAME>
    <NARRATION>{html.escape(narration)}</NARRATION>
    <ALLLEDGERENTRIES.LIST>
      <LEDGERNAME>{html.escape(entry.debit_ledger)}</LEDGERNAME>
      <ISDEEMEDPOSITIVE>Yes</ISDEEMEDPOSITIVE>
      <AMOUNT>{debit_amount}</AMOUNT>
    </ALLLEDGERENTRIES.LIST>
    <ALLLEDGERENTRIES.LIST>
      <LEDGERNAME>{html.escape(entry.credit_ledger)}</LEDGERNAME>
      <ISDEEMEDPOSITIVE>No</ISDEEMEDPOSITIVE>
      <AMOUNT>{credit_amount}</AMOUNT>
    </ALLLEDGERENTRIES.LIST>
  </VOUCHER>
</TALLYMESSAGE>""".strip()


def ledger_xml(
    name: str,
    parent: str,
    billwise: bool = False,
    opening_balance: float = 0.0,
    action: str = "Create",
    gstin: str = "",
) -> str:
    clean_name = html.escape(name.strip())
    clean_parent = html.escape(parent.strip())
    billwise_text = "Yes" if billwise else "No"
    opening_xml = f"\n    <OPENINGBALANCE>-{opening_balance:.2f}</OPENINGBALANCE>" if opening_balance else ""
    gstin_clean = gstin.strip().upper()
    gst_xml = ""
    if GSTIN_RE.fullmatch(gstin_clean):
        state_name = GST_STATE_NAMES.get(gstin_clean[:2], "")
        state_text = xml_text(state_name)
        gst_xml = f"""
    <COUNTRYNAME>India</COUNTRYNAME>
    <LEDSTATENAME>{state_text}</LEDSTATENAME>
    <GSTREGISTRATIONTYPE>Regular</GSTREGISTRATIONTYPE>
    <PARTYGSTIN>{xml_text(gstin_clean)}</PARTYGSTIN>
    <LEDMAILINGDETAILS.LIST>
      <APPLICABLEFROM>20250401</APPLICABLEFROM>
      <MAILINGNAME>{clean_name}</MAILINGNAME>
      <COUNTRY>India</COUNTRY>
      <STATE>{state_text}</STATE>
    </LEDMAILINGDETAILS.LIST>
    <LEDGSTREGDETAILS.LIST>
      <APPLICABLEFROM>20250401</APPLICABLEFROM>
      <GSTREGISTRATIONTYPE>Regular</GSTREGISTRATIONTYPE>
      <STATE>{state_text}</STATE>
      <GSTIN>{xml_text(gstin_clean)}</GSTIN>
      <PLACEOFSUPPLY>{state_text}</PLACEOFSUPPLY>
      <ISOTHTERRITORYASSESSEE>No</ISOTHTERRITORYASSESSEE>
      <CONSIDERPURCHASEFOREXPORT>No</CONSIDERPURCHASEFOREXPORT>
      <ISTRANSPORTER>No</ISTRANSPORTER>
      <ISCOMMONPARTY>No</ISCOMMONPARTY>
    </LEDGSTREGDETAILS.LIST>"""
    return f"""
<TALLYMESSAGE xmlns:UDF="TallyUDF">
  <LEDGER NAME="{clean_name}" ACTION="{html.escape(action)}">
    <NAME>{clean_name}</NAME>
    <PARENT>{clean_parent}</PARENT>
    <ISBILLWISEON>{billwise_text}</ISBILLWISEON>
    <AFFECTSSTOCK>No</AFFECTSSTOCK>
    <ISDEEMEDPOSITIVE>No</ISDEEMEDPOSITIVE>{gst_xml}{opening_xml}
  </LEDGER>
</TALLYMESSAGE>""".strip()


def ledger_gstin_update_xml(name: str, gstins: Iterable[str]) -> str:
    clean_name = html.escape(name.strip())
    valid_gstins = sorted({
        str(gstin).strip().upper()
        for gstin in gstins
        if GSTIN_RE.fullmatch(str(gstin).strip().upper())
    })
    if not valid_gstins:
        return ""
    primary_gstin = valid_gstins[0]
    state_name = GST_STATE_NAMES.get(primary_gstin[:2], "")
    state_text = xml_text(state_name)
    registration_xml = "\n".join(
        f"""    <LEDGSTREGDETAILS.LIST>
      <APPLICABLEFROM>20250401</APPLICABLEFROM>
      <GSTREGISTRATIONTYPE>Regular</GSTREGISTRATIONTYPE>
      <STATE>{xml_text(GST_STATE_NAMES.get(gstin[:2], ""))}</STATE>
      <GSTIN>{xml_text(gstin)}</GSTIN>
      <PLACEOFSUPPLY>{xml_text(GST_STATE_NAMES.get(gstin[:2], ""))}</PLACEOFSUPPLY>
      <ISOTHTERRITORYASSESSEE>No</ISOTHTERRITORYASSESSEE>
      <CONSIDERPURCHASEFOREXPORT>No</CONSIDERPURCHASEFOREXPORT>
      <ISTRANSPORTER>No</ISTRANSPORTER>
      <ISCOMMONPARTY>No</ISCOMMONPARTY>
    </LEDGSTREGDETAILS.LIST>"""
        for gstin in valid_gstins
    )
    return f"""
<TALLYMESSAGE xmlns:UDF="TallyUDF">
  <LEDGER NAME="{clean_name}" ACTION="Alter">
    <NAME>{clean_name}</NAME>
    <COUNTRYNAME>India</COUNTRYNAME>
    <LEDSTATENAME>{state_text}</LEDSTATENAME>
    <GSTREGISTRATIONTYPE>Regular</GSTREGISTRATIONTYPE>
    <PARTYGSTIN>{xml_text(primary_gstin)}</PARTYGSTIN>
    <LEDMAILINGDETAILS.LIST>
      <APPLICABLEFROM>20250401</APPLICABLEFROM>
      <MAILINGNAME>{clean_name}</MAILINGNAME>
      <COUNTRY>India</COUNTRY>
      <STATE>{state_text}</STATE>
    </LEDMAILINGDETAILS.LIST>
{registration_xml}
  </LEDGER>
</TALLYMESSAGE>""".strip()


def validate_gstin_update_xml(xml: str, expected_ledgers: int) -> None:
    root = ET.fromstring(xml)
    ledgers = root.findall(".//LEDGER")
    if len(ledgers) != expected_ledgers:
        raise ValueError(
            f"GSTIN update safety check failed: expected {expected_ledgers} ledgers, found {len(ledgers)}."
        )
    if root.findall(".//VOUCHER"):
        raise ValueError("GSTIN update safety check failed: voucher data is not allowed.")
    for node in root.iter():
        action = node.attrib.get("ACTION", "")
        if action and action != "Alter":
            raise ValueError(f"GSTIN update safety check failed: destructive or unexpected action '{action}'.")
        if "DELETE" in node.tag.upper():
            raise ValueError("GSTIN update safety check failed: delete instructions are not allowed.")


def unit_xml(symbol: str) -> str:
    clean = xml_attr(symbol.strip())
    clean_text = xml_text(symbol.strip())
    return f"""
<TALLYMESSAGE xmlns:UDF="TallyUDF">
  <UNIT NAME="{clean}" RESERVEDNAME="" ACTION="Create">
    <NAME>{clean_text}</NAME>
    <ISSIMPLEUNIT>Yes</ISSIMPLEUNIT>
    <DECIMALPLACES>4</DECIMALPLACES>
  </UNIT>
</TALLYMESSAGE>""".strip()


def stock_group_xml(name: str = "Imported Stock Items") -> str:
    clean = xml_attr(name.strip())
    clean_text = xml_text(name.strip())
    return f"""
<TALLYMESSAGE xmlns:UDF="TallyUDF">
  <STOCKGROUP NAME="{clean}" ACTION="Create">
    <NAME>{clean_text}</NAME>
    <PARENT></PARENT>
    <ISSUBLEDGER>No</ISSUBLEDGER>
    <ISADDABLE>Yes</ISADDABLE>
  </STOCKGROUP>
</TALLYMESSAGE>""".strip()


def stock_item_xml(item: dict) -> str:
    name_attr = xml_attr(str(item.get("name", "")).strip())
    name = xml_text(str(item.get("name", "")).strip())
    hsn = xml_text(str(item.get("hsn", "")).strip())
    unit = xml_text(item_unit(item))
    gst_xml = f"\n    <GSTAPPLICABLE>&#4; Applicable</GSTAPPLICABLE>" if hsn else ""
    hsn_xml = f"\n    <HSNCODE>{hsn}</HSNCODE>" if hsn else ""
    return f"""
<TALLYMESSAGE xmlns:UDF="TallyUDF">
  <STOCKITEM NAME="{name_attr}" ACTION="Create">
    <NAME>{name}</NAME>
    <PARENT>Imported Stock Items</PARENT>
    <BASEUNITS>{unit}</BASEUNITS>{gst_xml}{hsn_xml}
  </STOCKITEM>
</TALLYMESSAGE>""".strip()


def voucher_type_manual_xml(name: str) -> str:
    clean_attr = xml_attr(name.strip())
    clean_text = xml_text(name.strip())
    return f"""
<TALLYMESSAGE xmlns:UDF="TallyUDF">
  <VOUCHERTYPE NAME="{clean_attr}" RESERVEDNAME="{clean_attr}" ACTION="Alter">
    <NAME>{clean_text}</NAME>
    <PARENT>{clean_text}</PARENT>
    <NUMBERINGMETHOD>Manual</NUMBERINGMETHOD>
    <USEZEROENTRIES>No</USEZEROENTRIES>
    <ISACTIVE>Yes</ISACTIVE>
  </VOUCHERTYPE>
</TALLYMESSAGE>""".strip()


def write_setup_outputs(form: dict[str, list[str]]) -> Path:
    run_dir = RUNS_DIR / f"setup_{datetime.now().strftime('%Y%m%d_%H%M%S')}"
    run_dir.mkdir(parents=True, exist_ok=True)

    def field(name: str, default: str = "") -> str:
        return (form.get(name, [default])[0] or default).strip()

    def names(name: str) -> list[str]:
        text = field(name)
        return [part.strip() for part in text.split(",") if part.strip()]

    company = field("company_name", "My Company")
    bank = field("bank_ledger", "Bank")
    suppliers = names("supplier_ledgers")
    customers = names("customer_ledgers")

    ledgers = [
        {"name": bank, "parent": "Bank Accounts", "billwise": False},
        {"name": "Purchase Accounts", "parent": "Purchase Accounts", "billwise": False},
        {"name": "Purchase Expenses", "parent": "Purchase Accounts", "billwise": False},
    ]
    ledgers.extend({"name": name, "parent": "Sundry Creditors", "billwise": True} for name in suppliers)
    ledgers.extend({"name": name, "parent": "Sundry Debtors", "billwise": True} for name in customers)

    profile = {
        "company_name": company,
        "note": "Create/select this company in TallyPrime first, then import tallyprime_masters.xml as Masters.",
        "ledgers": ledgers,
    }
    (run_dir / "company_setup.json").write_text(json.dumps(profile, indent=2), encoding="utf-8")
    xml_body = "\n".join(ledger_xml(item["name"], item["parent"], bool(item["billwise"])) for item in ledgers)
    xml = f"""<ENVELOPE>
  <HEADER>
    <TALLYREQUEST>Import Data</TALLYREQUEST>
  </HEADER>
  <BODY>
    <IMPORTDATA>
      <REQUESTDESC>
        <REPORTNAME>All Masters</REPORTNAME>
      </REQUESTDESC>
      <REQUESTDATA>
{xml_body}
      </REQUESTDATA>
    </IMPORTDATA>
  </BODY>
</ENVELOPE>
"""
    (run_dir / "tallyprime_masters.xml").write_text(xml, encoding="utf-8")
    return run_dir


def raw_metric(raw: dict, key: str) -> float:
    value = raw.get(key, 0) or 0
    try:
        total = float(value)
    except (TypeError, ValueError):
        total = 0.0
    if total:
        return total
    for sheet in raw.get("sheets", []) or []:
        if isinstance(sheet, dict):
            total += raw_metric(sheet, key)
    return total


def write_outputs(entries: list[Entry], raw_extracts: list[dict]) -> Path:
    run_dir = RUNS_DIR / datetime.now().strftime("%Y%m%d_%H%M%S_%f")
    run_dir.mkdir(parents=True, exist_ok=True)
    run_id = f"{run_dir.name}-{uuid.uuid4().hex}"
    entries = [export_entry(entry) for entry in entries]
    rows = [asdict(e) for e in entries]
    with (run_dir / "review_entries.csv").open("w", newline="", encoding="utf-8") as f:
        writer = csv.DictWriter(f, fieldnames=list(rows[0].keys()) if rows else list(Entry.__dataclass_fields__.keys()))
        writer.writeheader()
        writer.writerows(rows)
    (run_dir / "tallyprime_import.json").write_text(json.dumps({"vouchers": rows}, indent=2), encoding="utf-8")
    (run_dir / "raw_extracts.json").write_text(json.dumps(raw_extracts, indent=2), encoding="utf-8")
    bill_entries = [entry for entry in entries if entry.source_kind == "Bill"]
    if bill_entries:
        taxable_total = round(sum(bill_accounting_sign(entry) * entry.amount for entry in bill_entries), 2)
        cgst_total = round(sum(bill_accounting_sign(entry) * entry.cgst_amount for entry in bill_entries), 2)
        sgst_total = round(sum(bill_accounting_sign(entry) * entry.sgst_amount for entry in bill_entries), 2)
        igst_total = round(sum(bill_accounting_sign(entry) * entry.igst_amount for entry in bill_entries), 2)
        tax_total = round(cgst_total + sgst_total + igst_total, 2)
        charge_total = round(sum(
            bill_accounting_sign(entry) * sum(float(charge.get("amount", 0) or 0) for charge in entry.charge_lines)
            for entry in bill_entries
        ), 2)
        round_off_total = round(sum(
            bill_accounting_sign(entry) * bill_rounding_adjustment(entry)
            for entry in bill_entries
        ), 2)
        invoice_total = round(taxable_total + tax_total + charge_total + round_off_total, 2)
        gross_invoice_total = round(sum(
            (entry.total_amount or entry.amount)
            for entry in bill_entries
            if bill_accounting_sign(entry) > 0
        ), 2)
        credit_note_total = round(sum(
            (entry.total_amount or entry.amount)
            for entry in bill_entries
            if bill_accounting_sign(entry) < 0
        ), 2)
        party_totals: dict[str, float] = {}
        voucher_counts: dict[str, int] = {}
        month_totals: dict[str, float] = {}
        month_counts: dict[str, int] = {}
        dates = []
        for entry in bill_entries:
            party = bill_tally_party(entry) or entry.party_ledger or "Suspense"
            signed_total = bill_accounting_sign(entry) * voucher_amount(entry)
            party_totals[party] = round(party_totals.get(party, 0.0) + signed_total, 2)
            voucher_counts[entry.voucher_type] = voucher_counts.get(entry.voucher_type, 0) + 1
            if entry.date:
                dates.append(entry.date)
                month_key = entry.date[:6]
                month_totals[month_key] = round(month_totals.get(month_key, 0.0) + signed_total, 2)
                month_counts[month_key] = month_counts.get(month_key, 0) + 1
        primary_voucher_type = "Sales" if voucher_counts.get("Sales", 0) >= voucher_counts.get("Purchase", 0) else "Purchase"
        main_ledger_label = "Sales Accounts" if primary_voucher_type == "Sales" else "Purchase Accounts"
        tax_prefix = "Output" if primary_voucher_type == "Sales" else "Input"
        party_total_label = "Customer ledger total" if primary_voucher_type == "Sales" else "Supplier ledger total"
        match_summary = {
            "bill_vouchers_generated": len(bill_entries),
            "voucher_counts": voucher_counts,
            "date_from": min(dates) if dates else "",
            "date_to": max(dates) if dates else "",
            "source_rows": int(sum(raw_metric(raw, "source_rows") for raw in raw_extracts)),
            "source_total": round(sum(raw_metric(raw, "source_total") for raw in raw_extracts), 2),
            "xml_rows": len(bill_entries),
            "xml_total": round(sum(bill_accounting_sign(entry) * (entry.total_amount or entry.amount) for entry in bill_entries), 2),
            "gross_invoice_total": gross_invoice_total,
            "credit_note_total": credit_note_total,
            "month_counts": dict(sorted(month_counts.items())),
            "month_totals": dict(sorted(month_totals.items())),
            "main_ledger_label": main_ledger_label,
            "tax_prefix": tax_prefix,
            "party_total_label": party_total_label,
            "main_ledger_total": taxable_total,
            "cgst_total": cgst_total,
            "sgst_total": sgst_total,
            "igst_total": igst_total,
            "gst_total": tax_total,
            "additional_charge_total": charge_total,
            "round_off_total": round_off_total,
            "party_ledger_total": invoice_total,
            "party_totals": dict(sorted(party_totals.items())),
            "tally_check_note": (
                f"{main_ledger_label} ledger shows the uploaded taxable total. "
                f"{party_total_label} is {main_ledger_label} + {tax_prefix} CGST + {tax_prefix} SGST + {tax_prefix} IGST."
            ),
        }
        match_summary["source_row_difference"] = match_summary["xml_rows"] - match_summary["source_rows"]
        match_summary["source_total_difference"] = round(match_summary["xml_total"] - match_summary["source_total"], 2)
        (run_dir / "import_match_summary.json").write_text(json.dumps(match_summary, indent=2), encoding="utf-8")
        with (run_dir / "source_vs_xml_check.csv").open("w", newline="", encoding="utf-8") as f:
            writer = csv.DictWriter(f, fieldnames=["check", "source", "xml", "difference", "status"])
            writer.writeheader()
            writer.writerow({
                "check": "rows",
                "source": match_summary["source_rows"],
                "xml": match_summary["xml_rows"],
                "difference": match_summary["source_row_difference"],
                "status": "OK" if match_summary["source_row_difference"] == 0 else "MISMATCH",
            })
            writer.writerow({
                "check": "total_amount",
                "source": f"{match_summary['source_total']:.2f}",
                "xml": f"{match_summary['xml_total']:.2f}",
                "difference": f"{match_summary['source_total_difference']:.2f}",
                "status": "OK" if abs(match_summary["source_total_difference"]) < 0.01 else "MISMATCH",
            })
        summary_lines = [
            "IMPORT MATCH SUMMARY",
            f"Bill vouchers generated: {len(bill_entries)}",
            f"Voucher counts: {', '.join(f'{k}={v}' for k, v in sorted(voucher_counts.items()))}",
            f"Date range: {match_summary['date_from']} to {match_summary['date_to']}",
            "",
            "Source vs generated XML:",
            f"Source rows: {match_summary['source_rows']} | XML rows: {match_summary['xml_rows']} | Difference: {match_summary['source_row_difference']}",
            f"Source total: {match_summary['source_total']:.2f} | XML total: {match_summary['xml_total']:.2f} | Difference: {match_summary['source_total_difference']:.2f}",
            "",
            "Month totals generated:",
        ]
        summary_lines.extend(
            f"{month}: rows={month_counts.get(month, 0)} total={amount:.2f}"
            for month, amount in sorted(month_totals.items())
        )
        summary_lines.extend([
            "",
            "Tally ledger totals to verify:",
            f"{main_ledger_label} total: {taxable_total:.2f}",
            f"{tax_prefix} CGST total: {cgst_total:.2f}",
            f"{tax_prefix} SGST total: {sgst_total:.2f}",
            f"{tax_prefix} IGST total: {igst_total:.2f}",
            f"GST total: {tax_total:.2f}",
            f"Additional charges total: {charge_total:.2f}",
            f"Round Off total: {round_off_total:.2f}",
            f"{party_total_label}: {invoice_total:.2f}",
            "",
            "Party totals:",
        ])
        summary_lines.extend(f"{name}: {amount:.2f}" for name, amount in sorted(party_totals.items()))
        summary_lines.extend([
            "",
            f"Note: {main_ledger_label} does not include GST. Compare the uploaded taxable value with {main_ledger_label}.",
        ])
        (run_dir / "import_match_summary.txt").write_text("\n".join(summary_lines), encoding="utf-8")
    opening_balance = next((float(raw.get("opening_balance", 0) or 0) for raw in raw_extracts if raw.get("opening_balance")), 0.0)
    opening_bank_ledger = next((raw.get("bank_ledger_name") for raw in raw_extracts if raw.get("opening_balance") and raw.get("bank_ledger_name")), current_bank_ledger())
    pdf_closing_balance = next((float(raw.get("closing_balance", 0) or 0) for raw in raw_extracts if raw.get("closing_balance")), 0.0)
    transaction_headers = sum(int(raw.get("transaction_headers", 0) or 0) for raw in raw_extracts)
    payment_total = round(sum(entry.amount for entry in entries if entry.voucher_type == "Payment"), 2)
    receipt_total = round(sum(entry.amount for entry in entries if entry.voucher_type == "Receipt"), 2)
    computed_closing = round(opening_balance - payment_total + receipt_total, 2)
    reconciliation = {
        "entries_generated": len(entries),
        "pdf_transaction_headers": transaction_headers,
        "payments_total": payment_total,
        "receipts_total": receipt_total,
        "opening_balance": opening_balance,
        "computed_closing_balance": computed_closing,
        "pdf_last_closing_balance": pdf_closing_balance,
        "difference": round(computed_closing - pdf_closing_balance, 2) if pdf_closing_balance else "",
    }
    with (run_dir / "reconciliation_summary.csv").open("w", newline="", encoding="utf-8") as f:
        writer = csv.DictWriter(f, fieldnames=list(reconciliation.keys()))
        writer.writeheader()
        writer.writerow(reconciliation)
    (run_dir / "reconciliation_summary.json").write_text(json.dumps(reconciliation, indent=2), encoding="utf-8")
    ledger_names: dict[str, str] = {}
    cash_party_heads: dict[str, str] = {}
    for entry in entries:
        if entry.source_kind != "Cash" or not entry.party_head.strip():
            continue
        party = entry.party_ledger.strip()
        head = entry.party_head.strip()
        previous = cash_party_heads.get(party)
        if previous and previous.casefold() != head.casefold():
            raise ValueError(f"Conflicting Party Head values for cash party '{party}': '{previous}' and '{head}'.")
        cash_party_heads[party] = head
    party_gstins: dict[str, set[str]] = {}
    stock_items: dict[str, dict] = {}
    units: set[str] = set()
    bank_statement_ledgers = {
        ledger.strip()
        for entry in entries
        if entry.source_kind == "Bank Statement"
        for ledger in (entry.debit_ledger, entry.credit_ledger)
        if ledger.strip() and ledger.strip().lower() != (entry.party_ledger or DEFAULT_SUSPENSE_LEDGER).strip().lower()
    }
    for entry in entries:
        for ledger_name in (entry.debit_ledger, entry.credit_ledger, entry.party_ledger):
            clean = ledger_name.strip()
            if not clean:
                continue
            if clean.lower() == DEFAULT_SUSPENSE_LEDGER.lower():
                ledger_names[clean] = DEFAULT_SUSPENSE_GROUP
            elif clean in bank_statement_ledgers or clean.lower() in {"bank", "cash"}:
                ledger_names[clean] = "Bank Accounts" if clean.lower() != "cash" else "Cash-in-Hand"
            elif entry.source_kind == "Bank Statement" and clean.lower() == (entry.party_ledger or "").strip().lower():
                ledger_names[clean] = DEFAULT_SUSPENSE_GROUP
            elif clean.lower() in {"purchase accounts", "purchase expenses"}:
                ledger_names[clean] = "Purchase Accounts"
            elif clean.lower() == "sales accounts":
                ledger_names[clean] = "Sales Accounts"
            elif clean.lower() == "expense":
                ledger_names[clean] = "Indirect Expenses"
            elif clean.lower() == "fixed assets":
                ledger_names[clean] = "Fixed Assets"
            elif entry.source_kind == "Bill" and clean.lower() == (entry.party_ledger or "").strip().lower() and bill_uses_output_tax(entry.voucher_type, entry.debit_ledger, entry.credit_ledger):
                ledger_names[clean] = "Sundry Debtors"
            elif entry.source_kind == "Bill" and clean.lower() == (entry.party_ledger or "").strip().lower():
                ledger_names[clean] = "Sundry Creditors"
            elif entry.source_kind == "Bill" and clean.lower() == (entry.debit_ledger or "").strip().lower() and entry.voucher_type in {"Purchase", "Credit Note"}:
                ledger_names[clean] = bill_main_ledger_parent(entry.voucher_type, clean)
            elif entry.source_kind == "Bill" and clean.lower() == (entry.credit_ledger or "").strip().lower() and entry.voucher_type in {"Sales", "Debit Note"}:
                ledger_names[clean] = bill_main_ledger_parent(entry.voucher_type, clean)
            elif entry.voucher_type == "Receipt":
                ledger_names[clean] = "Sundry Debtors"
            elif entry.voucher_type == "Purchase":
                ledger_names[clean] = "Sundry Creditors"
            else:
                ledger_names[clean] = "Sundry Creditors"
        if entry.source_kind == "Cash" and entry.party_ledger.strip():
            ledger_names[entry.party_ledger.strip()] = cash_party_heads.get(entry.party_ledger.strip()) or (
                "Sundry Debtors" if entry.voucher_type == "Receipt" else "Sundry Creditors"
            )
        if entry.source_kind == "Bill":
            mapped_party = bill_tally_party(entry)
            if mapped_party:
                uses_output_tax = bill_uses_output_tax(entry.voucher_type, entry.debit_ledger, entry.credit_ledger)
                ledger_names[mapped_party] = "Sundry Debtors" if uses_output_tax else "Sundry Creditors"
                gstin = (entry.party_gstin or "").strip().upper()
                if GSTIN_RE.fullmatch(gstin):
                    party_gstins.setdefault(mapped_party, set()).add(gstin)
            if entry.cgst_amount:
                ledger_names["Output CGST" if uses_output_tax else "Input CGST"] = "Duties & Taxes"
            if entry.sgst_amount:
                ledger_names["Output SGST" if uses_output_tax else "Input SGST"] = "Duties & Taxes"
            if entry.igst_amount:
                ledger_names["Output IGST" if uses_output_tax else "Input IGST"] = "Duties & Taxes"
            for charge in entry.charge_lines:
                ledger = str(charge.get("ledger", "")).strip()
                if ledger:
                    if re.search(r"\b(input|output)\s+(cess|tcs|tds|vat)|\b(tcs|tds|vat|cess)\b|tax", ledger, re.I):
                        ledger_names[ledger] = "Duties & Taxes"
                    else:
                        ledger_names[ledger] = "Indirect Expenses"
            if abs(bill_rounding_adjustment(entry)) >= 0.01:
                ledger_names["Round Off"] = "Indirect Expenses"
            for item in entry.inventory_items:
                name = str(item.get("name", "")).strip()
                if name:
                    stock_items[name] = item
                unit = item_unit(item)
                if unit:
                    units.add(unit)
    ledger_masters_body = "\n".join(
        ledger_xml(
            name,
            parent,
            billwise=parent in {"Sundry Creditors", "Sundry Debtors"},
            opening_balance=opening_balance if name == opening_bank_ledger else 0.0,
            gstin=sorted(party_gstins.get(name, set()))[0] if party_gstins.get(name) else "",
        )
        for name, parent in sorted(ledger_names.items())
    )
    gst_alter_body = "\n".join(
        ledger_gstin_update_xml(name, gstins)
        for name, gstins in sorted(party_gstins.items())
        if name in ledger_names
    )
    inventory_masters_body = "\n".join(
        [unit_xml(unit) for unit in sorted(units)] +
        ([stock_group_xml()] if stock_items else []) +
        [stock_item_xml(item) for _, item in sorted(stock_items.items())]
    )
    voucher_type_masters_body = "\n".join(
        voucher_type_manual_xml(voucher_type)
        for voucher_type in sorted({
            entry.voucher_type
            for entry in entries
            if entry.source_kind == "Bill" and entry.voucher_type in {"Sales", "Purchase", "Debit Note", "Credit Note"}
        })
    )
    masters_body = "\n".join(
        part
        for part in (ledger_masters_body, inventory_masters_body, voucher_type_masters_body)
        if part
    )
    masters_xml = f"""<ENVELOPE>
  <HEADER>
    <TALLYREQUEST>Import Data</TALLYREQUEST>
  </HEADER>
  <BODY>
    <IMPORTDATA>
      <REQUESTDESC>
        <REPORTNAME>All Masters</REPORTNAME>
        <STATICVARIABLES>
          <IMPORTDUPS>@@DUPMODIFY</IMPORTDUPS>
        </STATICVARIABLES>
      </REQUESTDESC>
      <REQUESTDATA>
{masters_body}
      </REQUESTDATA>
    </IMPORTDATA>
  </BODY>
</ENVELOPE>
"""
    (run_dir / "required_masters.xml").write_text(masters_xml, encoding="utf-8")
    (run_dir / "1_import_masters.xml").write_text(masters_xml, encoding="utf-8")
    if gst_alter_body:
        gst_update_xml = f"""<ENVELOPE>
  <HEADER>
    <TALLYREQUEST>Import Data</TALLYREQUEST>
  </HEADER>
  <BODY>
    <IMPORTDATA>
      <REQUESTDESC>
        <REPORTNAME>All Masters</REPORTNAME>
        <STATICVARIABLES>
          <IMPORTDUPS>@@DUPMODIFY</IMPORTDUPS>
        </STATICVARIABLES>
      </REQUESTDESC>
      <REQUESTDATA>
{gst_alter_body}
      </REQUESTDATA>
    </IMPORTDATA>
  </BODY>
</ENVELOPE>
"""
        validate_gstin_update_xml(gst_update_xml, len(party_gstins))
        (run_dir / "1A_update_party_gstin.xml").write_text(gst_update_xml, encoding="utf-8")
        with (run_dir / "gstin_update_check.csv").open("w", newline="", encoding="utf-8-sig") as gst_audit:
            writer = csv.writer(gst_audit)
            writer.writerow(["party_ledger", "gstin", "state", "xml_action", "status"])
            for name, gstins in sorted(party_gstins.items()):
                for gstin in sorted(gstins):
                    state_name = GST_STATE_NAMES.get(gstin[:2], "")
                    writer.writerow([name, gstin, state_name, "Alter", "Ready"])
    if opening_balance:
        update_bank_xml = f"""<ENVELOPE>
  <HEADER>
    <TALLYREQUEST>Import Data</TALLYREQUEST>
  </HEADER>
  <BODY>
    <IMPORTDATA>
      <REQUESTDESC>
        <REPORTNAME>All Masters</REPORTNAME>
      </REQUESTDESC>
      <REQUESTDATA>
{ledger_xml(next((raw.get("bank_ledger_name") for raw in raw_extracts if raw.get("opening_balance") and raw.get("bank_ledger_name")), current_bank_ledger()), "Bank Accounts", opening_balance=opening_balance, action="Alter")}
      </REQUESTDATA>
    </IMPORTDATA>
  </BODY>
</ENVELOPE>
"""
        (run_dir / "update_bank_opening.xml").write_text(update_bank_xml, encoding="utf-8")
    opening_alter_body = ""
    if opening_balance:
        opening_alter_body = ledger_xml(opening_bank_ledger, "Bank Accounts", opening_balance=opening_balance, action="Alter")
    xml_body = "\n".join(
        voucher_xml(e, run_id)
        for e in entries
        if e.amount > 0
    )
    import_body = "\n".join(part for part in (opening_alter_body, xml_body) if part)
    xml = f"""<ENVELOPE>
  <HEADER>
    <TALLYREQUEST>Import Data</TALLYREQUEST>
  </HEADER>
  <BODY>
    <IMPORTDATA>
      <REQUESTDESC>
        <REPORTNAME>Vouchers</REPORTNAME>
      </REQUESTDESC>
      <REQUESTDATA>
{import_body}
      </REQUESTDATA>
    </IMPORTDATA>
  </BODY>
</ENVELOPE>
"""
    (run_dir / "tallyprime_import.xml").write_text(xml, encoding="utf-8")
    (run_dir / "2_import_vouchers.xml").write_text(xml, encoding="utf-8")
    dated_entries = [entry for entry in entries if normalize_date(entry.date)]
    period_line = ""
    if dated_entries:
        from_date = min(normalize_date(entry.date) for entry in dated_entries)
        to_date = max(normalize_date(entry.date) for entry in dated_entries)
        period_line = (
            f"After import, in Tally press F2 and set Period From {human_date(from_date)} "
            f"To {human_date(to_date)} so the imported vouchers are visible.\n"
        )
    steps_text = (
        "Step 1: Import 1_import_masters.xml with Tally import type set to Masters.\n"
        "Step 1A: Import 1A_update_party_gstin.xml as Masters to update GSTIN on existing party ledgers.\n"
        "Step 2: Import 2_import_vouchers.xml with Tally import type set to Transactions/Vouchers.\n"
        "Bill vouchers are exported as Purchase/Sales invoice vouchers with stock item name, quantity, unit, and rate.\n"
        f"{period_line}"
        "Always import from the latest_export folder to avoid using an older downloaded XML by mistake.\n"
    )
    (run_dir / "import_steps.txt").write_text(steps_text, encoding="utf-8")
    refresh_latest_export(run_dir)
    return run_dir


def filter_entries_by_date(entries: list[Entry], date_from: str = "", date_to: str = "") -> list[Entry]:
    start = normalize_date(date_from)
    end = normalize_date(date_to)
    if not start and not end:
        return entries
    filtered = []
    for entry in entries:
        if start and entry.date < start:
            continue
        if end and entry.date > end:
            continue
        filtered.append(entry)
    return filtered


def active_entries() -> list[Entry]:
    entries: list[Entry] = []
    for item in ACTIVE_FILES.values():
        entries.extend(item["entries"])
    return entries


def active_raw_extracts() -> list[dict]:
    extracts: list[dict] = []
    for item in ACTIVE_FILES.values():
        extracts.extend(item["raw_extracts"])
    return extracts


def rebuild_active_outputs() -> Path | None:
    global LAST_RUN_DIR
    entries = active_entries()
    if not entries:
        LAST_RUN_DIR = None
        return None
    LAST_RUN_DIR = write_outputs(entries, active_raw_extracts())
    return LAST_RUN_DIR


def active_bill_entries() -> list[Entry]:
    entries: list[Entry] = []
    for item in BILL_FILES.values():
        entries.extend(item["entries"])
    return entries


def active_bill_raw_extracts() -> list[dict]:
    extracts: list[dict] = []
    for item in BILL_FILES.values():
        extracts.extend(item["raw_extracts"])
    return extracts


def rebuild_bill_outputs() -> Path | None:
    global BILL_LAST_RUN_DIR
    entries = active_bill_entries()
    if not entries:
        BILL_LAST_RUN_DIR = None
        return None
    BILL_LAST_RUN_DIR = write_outputs(entries, active_bill_raw_extracts())
    return BILL_LAST_RUN_DIR


def active_cash_entries() -> list[Entry]:
    entries: list[Entry] = []
    for item in CASH_FILES.values():
        entries.extend(item["entries"])
    return entries


def active_cash_raw_extracts() -> list[dict]:
    extracts: list[dict] = []
    for item in CASH_FILES.values():
        extracts.extend(item["raw_extracts"])
    return extracts


def rebuild_cash_outputs() -> Path | None:
    global CASH_LAST_RUN_DIR
    all_entries = active_cash_entries()
    export_entries = [entry for entry in all_entries if normalize_date(entry.date) and entry.amount > 0]
    if not export_entries:
        CASH_LAST_RUN_DIR = None
        return None
    CASH_LAST_RUN_DIR = write_outputs(export_entries, active_cash_raw_extracts())
    return CASH_LAST_RUN_DIR


def refresh_latest_export(run_dir: Path) -> None:
    LATEST_EXPORT_DIR.mkdir(exist_ok=True)
    keep_names = {
        "1_import_masters.xml",
        "1A_update_party_gstin.xml",
        "gstin_update_check.csv",
        "2_import_vouchers.xml",
        "required_masters.xml",
        "tallyprime_import.xml",
        "review_entries.csv",
        "import_match_summary.json",
        "import_match_summary.txt",
        "source_vs_xml_check.csv",
        "raw_extracts.json",
        "import_steps.txt",
    }
    for old in LATEST_EXPORT_DIR.iterdir():
        if old.is_file():
            old.unlink()
    for name in keep_names:
        src = run_dir / name
        if src.exists():
            shutil.copy2(src, LATEST_EXPORT_DIR / name)


def format_bill_items(entry: Entry) -> str:
    lines: list[str] = []
    for item in entry.inventory_items or []:
        qty = f"{item.get('quantity', '')} {item.get('unit', '')}".strip()
        lines.append(
            " | ".join([
                str(item.get("name", "")).strip(),
                str(item.get("hsn", "")).strip(),
                qty,
                f"{float(item.get('rate', 0) or 0):.2f}",
                f"{float(item.get('amount', 0) or 0):.2f}",
            ])
        )
    return "\n".join(line for line in lines if line.strip(" |"))


def format_item_column(entry: Entry, key: str) -> str:
    values: list[str] = []
    for item in entry.inventory_items or []:
        if key == "quantity":
            values.append(f"{item.get('quantity', '')} {item.get('unit', '')}".strip())
        elif key in {"rate", "amount"}:
            values.append(f"{float(item.get(key, 0) or 0):.2f}")
        else:
            values.append(str(item.get(key, "")).strip())
    return "\n".join(values)


def display_date(date_text: str) -> str:
    normalized = normalize_date(date_text)
    if re.fullmatch(r"\d{8}", normalized):
        year, month, day = normalized[0:4], normalized[4:6], normalized[6:8]
        mode = current_date_parse_mode()
        formats = {
            "dmy": f"{day}-{month}-{year}",
            "mdy": f"{month}-{day}-{year}",
            "ymd": f"{year}-{month}-{day}",
            "dym": f"{day}-{year}-{month}",
            "myd": f"{month}-{year}-{day}",
            "ydm": f"{year}-{day}-{month}",
        }
        # Auto detection defaults to the Indian DD-MM-YYYY review format.
        return formats.get(mode, formats["dmy"])
    return date_text


def form_field_changed(form: dict[str, list[str]], key: str, rendered_value: str) -> bool:
    return key in form and str(form[key][0]) != str(rendered_value)


def signed_form_money(value: object) -> float:
    text = str(value or "").strip()
    amount = money(text)
    return -amount if "-" in text or ("(" in text and ")" in text) else amount


def human_date(date_text: str) -> str:
    normalized = normalize_date(date_text)
    if re.fullmatch(r"\d{8}", normalized):
        return f"{normalized[6:8]}-{normalized[4:6]}-{normalized[0:4]}"
    return date_text


def charge_amount(entry: Entry, ledger: str) -> float:
    target = ledger.strip().lower()
    for charge in entry.charge_lines or []:
        if str(charge.get("ledger", "")).strip().lower() == target:
            return float(charge.get("amount", 0) or 0)
    return 0.0


def charge_hsn(entry: Entry, ledger: str) -> str:
    target = ledger.strip().lower()
    for charge in entry.charge_lines or []:
        if str(charge.get("ledger", "")).strip().lower() == target:
            return str(charge.get("hsn", "") or "").strip()
    if target == "loading & cutting charges":
        return "8428"
    if target == "freight":
        return "9965"
    return ""


def all_bill_charge_ledgers() -> list[str]:
    ledgers: dict[str, str] = {}
    for item in BILL_FILES.values():
        for entry in item.get("entries", []):
            for charge in entry.charge_lines or []:
                ledger = str(charge.get("ledger", "")).strip()
                if ledger:
                    ledgers[ledger.lower()] = ledger
    preferred = ["Loading & Cutting Charges", "Freight", "Round Off"]
    ordered = [ledger for ledger in preferred if ledger.lower() in ledgers]
    ordered.extend(ledger for key, ledger in sorted(ledgers.items()) if ledger not in ordered)
    return ordered


def build_charge_lines_from_values(values: dict[str, float], existing: list[dict]) -> list[dict]:
    existing_hsns = {str(charge.get("ledger", "")).strip().lower(): str(charge.get("hsn", "") or "").strip() for charge in existing or []}
    lines: list[dict] = []
    for ledger, amount in values.items():
        clean = normalize_charge_ledger(ledger)
        if amount:
            lines.append({"ledger": clean, "hsn": existing_hsns.get(clean.lower(), ""), "amount": amount})
    return lines


def parse_bill_items_text(text: str, existing: list[dict]) -> list[dict]:
    parsed: list[dict] = []
    for raw_line in text.splitlines():
        line = raw_line.strip()
        if not line:
            continue
        parts = [part.strip() for part in line.split("|")]
        if len(parts) < 5:
            continue
        qty_text = parts[2]
        qty_match = re.match(r"([0-9,.]+)\s*(.*)", qty_text)
        quantity = qty_match.group(1).replace(",", "") if qty_match else ""
        unit = qty_match.group(2).strip() if qty_match else ""
        parsed.append({
            "name": clean_item_name(parts[0]),
            "hsn": parts[1],
            "quantity": quantity,
            "unit": unit,
            "rate": money(parts[3]),
            "amount": money(parts[4]),
        })
    return parsed or list(existing or [])


def parse_bill_items_columns(
    names_text: str,
    hsns_text: str,
    quantities_text: str,
    rates_text: str,
    amounts_text: str,
    existing: list[dict],
) -> list[dict]:
    names = [line.strip() for line in names_text.splitlines()]
    hsns = [line.strip() for line in hsns_text.splitlines()]
    quantities = [line.strip() for line in quantities_text.splitlines()]
    rates = [line.strip() for line in rates_text.splitlines()]
    amounts = [line.strip() for line in amounts_text.splitlines()]
    count = max(len(names), len(hsns), len(quantities), len(rates), len(amounts))
    parsed: list[dict] = []
    for idx in range(count):
        name = names[idx] if idx < len(names) else ""
        if not name:
            continue
        qty_text = quantities[idx] if idx < len(quantities) else ""
        qty_match = re.match(r"([0-9,.]+)\s*(.*)", qty_text)
        quantity = qty_match.group(1).replace(",", "") if qty_match else ""
        unit = qty_match.group(2).strip() if qty_match else ""
        parsed.append({
            "name": clean_item_name(name),
            "hsn": hsns[idx] if idx < len(hsns) else "",
            "quantity": quantity,
            "unit": unit,
            "rate": money(rates[idx] if idx < len(rates) else ""),
            "amount": money(amounts[idx] if idx < len(amounts) else ""),
        })
    return parsed or list(existing or [])


def update_bill_entry_from_form(
    entry: Entry,
    form: dict[str, list[str]],
    prefix: str,
    charge_ledgers: list[str],
) -> Entry:
    def submitted(field: str, rendered: str) -> str:
        return str(form.get(prefix + field, [rendered])[0])

    voucher_type_text = submitted("voucher_type", entry.voucher_type)
    voucher_type = voucher_type_text.strip() or entry.voucher_type

    rendered_date = display_date(entry.date)
    date_text = submitted("date", rendered_date).strip()
    date = entry.date if date_text == rendered_date else (normalize_date(date_text) or entry.date)

    party_text = submitted("party_ledger", entry.party_ledger)
    debit_text = submitted("debit_ledger", entry.debit_ledger)
    credit_text = submitted("credit_ledger", entry.credit_ledger)
    party_ledger = party_text.strip() or entry.party_ledger
    debit_ledger = debit_text.strip() or entry.debit_ledger
    credit_ledger = credit_text.strip() or entry.credit_ledger

    rendered_voucher_number = bill_number_from_entry(entry)
    voucher_number = submitted("voucher_number", rendered_voucher_number).strip()
    narration = submitted("narration", entry.narration).strip()

    amount_text = submitted("amount", f"{entry.amount:.2f}")
    cgst_text = submitted("cgst_amount", f"{entry.cgst_amount:.2f}")
    sgst_text = submitted("sgst_amount", f"{entry.sgst_amount:.2f}")
    igst_text = submitted("igst_amount", f"{entry.igst_amount:.2f}")
    rendered_total = entry.total_amount or entry.amount
    total_text = submitted("total_amount", f"{rendered_total:.2f}")

    amount_changed = amount_text != f"{entry.amount:.2f}"
    cgst_changed = cgst_text != f"{entry.cgst_amount:.2f}"
    sgst_changed = sgst_text != f"{entry.sgst_amount:.2f}"
    igst_changed = igst_text != f"{entry.igst_amount:.2f}"
    total_changed = total_text != f"{rendered_total:.2f}"

    amount_value = signed_form_money(amount_text) if amount_changed else entry.amount
    cgst_amount = signed_form_money(cgst_text) if cgst_changed else entry.cgst_amount
    sgst_amount = signed_form_money(sgst_text) if sgst_changed else entry.sgst_amount
    igst_amount = signed_form_money(igst_text) if igst_changed else entry.igst_amount

    item_fields = {
        "item_names": format_item_column(entry, "name"),
        "item_hsns": format_item_column(entry, "hsn"),
        "item_quantities": format_item_column(entry, "quantity"),
        "item_rates": format_item_column(entry, "rate"),
        "item_amounts": format_item_column(entry, "amount"),
    }
    item_values = {field: submitted(field, rendered) for field, rendered in item_fields.items()}
    items_changed = any(item_values[field] != rendered for field, rendered in item_fields.items())
    inventory_items = (
        parse_bill_items_columns(
            item_values["item_names"],
            item_values["item_hsns"],
            item_values["item_quantities"],
            item_values["item_rates"],
            item_values["item_amounts"],
            list(entry.inventory_items or []),
        )
        if items_changed
        else [dict(item) for item in entry.inventory_items or []]
    )

    charge_values: dict[str, float] = {}
    charges_changed = False
    for charge_index, ledger_name in enumerate(charge_ledgers):
        rendered_charge = f"{charge_amount(entry, ledger_name):.2f}"
        amount_key = f"charge_amount:{charge_index}"
        ledger_key = f"charge_ledger:{charge_index}"
        posted_ledger = submitted(ledger_key, ledger_name).strip() or ledger_name
        posted_amount = submitted(amount_key, rendered_charge)
        charges_changed = charges_changed or posted_ledger != ledger_name or posted_amount != rendered_charge
        charge_values[posted_ledger] = signed_form_money(posted_amount)
    charge_lines = (
        build_charge_lines_from_values(charge_values, list(entry.charge_lines or []))
        if charges_changed
        else [dict(charge) for charge in entry.charge_lines or []]
    )

    if (items_changed or charges_changed) and inventory_items and not amount_changed:
        item_total = round(sum(float(item.get("amount", 0) or 0) for item in inventory_items), 2)
        taxable_charges = round(
            sum(
                float(charge.get("amount", 0) or 0)
                for charge in charge_lines
                if str(charge.get("ledger", "")).strip().lower() != "round off"
            ),
            2,
        )
        amount_value = round(item_total + taxable_charges, 2)

    monetary_components_changed = any([
        amount_changed,
        cgst_changed,
        sgst_changed,
        igst_changed,
        items_changed,
        charges_changed,
    ])
    if total_changed:
        total_amount = signed_form_money(total_text)
    elif monetary_components_changed:
        item_total = round(sum(float(item.get("amount", 0) or 0) for item in inventory_items), 2)
        charge_total = round(sum(float(charge.get("amount", 0) or 0) for charge in charge_lines), 2)
        taxable_base = item_total if inventory_items else amount_value
        total_amount = round(taxable_base + charge_total + cgst_amount + sgst_amount + igst_amount, 2)
    else:
        total_amount = entry.total_amount

    return Entry(
        source_file=entry.source_file,
        source_kind=entry.source_kind,
        voucher_type=voucher_type,
        date=date,
        party_ledger=party_ledger,
        debit_ledger=debit_ledger,
        credit_ledger=credit_ledger,
        amount=amount_value,
        narration=narration[:220],
        confidence=entry.confidence,
        needs_review=entry.needs_review,
        cgst_amount=cgst_amount,
        sgst_amount=sgst_amount,
        igst_amount=igst_amount,
        total_amount=total_amount,
        inventory_items=inventory_items,
        charge_lines=charge_lines,
        voucher_number=voucher_number[:80],
        party_gstin=entry.party_gstin,
        party_head=entry.party_head,
    )


def update_statement_entry_from_form(entry: Entry, form: dict[str, list[str]], prefix: str) -> Entry:
    def submitted(field: str, rendered: str) -> str:
        return str(form.get(prefix + field, [rendered])[0])

    rendered_date = display_date(entry.date)
    date_text = submitted("date", rendered_date).strip()
    date = entry.date if date_text == rendered_date else (normalize_date(date_text) or entry.date)

    rendered_amount = f"{entry.amount:.2f}"
    amount_text = submitted("amount", rendered_amount)
    amount = signed_form_money(amount_text) if amount_text != rendered_amount else entry.amount

    party_ledger = submitted("party_ledger", entry.party_ledger).strip() or entry.party_ledger
    debit_ledger = submitted("debit_ledger", entry.debit_ledger).strip() or entry.debit_ledger
    credit_ledger = submitted("credit_ledger", entry.credit_ledger).strip() or entry.credit_ledger
    voucher_type = submitted("voucher_type", entry.voucher_type).strip() or entry.voucher_type
    voucher_number = submitted("voucher_number", entry.voucher_number).strip()
    narration = submitted("narration", entry.narration).strip()
    needs_review = submitted("needs_review", entry.needs_review).strip() or entry.needs_review

    return Entry(
        source_file=entry.source_file,
        source_kind=entry.source_kind,
        voucher_type=voucher_type,
        date=date,
        party_ledger=party_ledger,
        debit_ledger=debit_ledger,
        credit_ledger=credit_ledger,
        amount=amount,
        narration=narration[:220],
        confidence=entry.confidence,
        needs_review=needs_review,
        cgst_amount=entry.cgst_amount,
        sgst_amount=entry.sgst_amount,
        igst_amount=entry.igst_amount,
        total_amount=entry.total_amount,
        inventory_items=[dict(item) for item in entry.inventory_items or []],
        charge_lines=[dict(charge) for charge in entry.charge_lines or []],
        voucher_number=voucher_number[:80],
        party_gstin=entry.party_gstin,
        party_head=submitted("party_head", entry.party_head).strip(),
    )


def render_page(message: str = "", run_dir: Path | None = None, entries: list[Entry] | None = None) -> bytes:
    if entries is None:
        entries = active_entries()
    if run_dir is None:
        run_dir = LAST_RUN_DIR
    date_options = date_format_options(current_date_parse_mode())
    date_placeholder = date_format_placeholder(current_date_parse_mode())
    rows_html = ""
    if ACTIVE_FILES:
        for file_id, item in ACTIVE_FILES.items():
            for index, e in enumerate(item["entries"]):
                prefix = f"entry:{file_id}:{index}"
                search_text = " ".join([
                    e.source_file,
                    e.voucher_number,
                    e.voucher_type,
                    e.date,
                    display_date(e.date),
                    e.party_ledger,
                    e.debit_ledger,
                    e.credit_ledger,
                    f"{e.amount:.2f}",
                    e.narration,
                    e.confidence,
                    e.needs_review,
                ])
                rows_html += f"""
                <tr class="entry-row" data-search="{html.escape(search_text.lower())}">
                  <td><input type="checkbox" class="entry-row-check" aria-label="Select row"></td>
                  <td>{html.escape(e.source_file)}</td>
                  <td><input class="small-input" name="{prefix}:voucher_number" value="{html.escape(e.voucher_number)}"></td>
                  <td><input class="small-input" name="{prefix}:voucher_type" value="{html.escape(e.voucher_type)}"></td>
                  <td><input class="small-input date-text-input" type="text" inputmode="numeric" placeholder="{date_placeholder}" name="{prefix}:date" value="{html.escape(display_date(e.date))}"></td>
                  <td><input class="ledger-input" name="{prefix}:party_ledger" value="{html.escape(e.party_ledger)}"></td>
                  <td><input class="ledger-input" name="{prefix}:debit_ledger" value="{html.escape(e.debit_ledger)}"></td>
                  <td><input class="ledger-input" name="{prefix}:credit_ledger" value="{html.escape(e.credit_ledger)}"></td>
                  <td><input class="amount-input" name="{prefix}:amount" value="{e.amount:.2f}"></td>
                  <td><input class="narration-input" name="{prefix}:narration" value="{html.escape(e.narration)}"></td>
                  <td>{html.escape(e.confidence)}</td>
                  <td><input class="small-input" name="{prefix}:needs_review" value="{html.escape(e.needs_review)}"></td>
                </tr>"""
    elif entries:
        for e in entries:
            rows_html += f"""
            <tr>
              <td></td>
              <td>{html.escape(e.source_file)}</td>
              <td>{html.escape(e.voucher_number)}</td>
              <td>{html.escape(e.voucher_type)}</td>
              <td>{html.escape(e.date)}</td>
              <td>{html.escape(e.party_ledger)}</td>
              <td>{html.escape(e.debit_ledger)}</td>
              <td>{html.escape(e.credit_ledger)}</td>
              <td class="num">{e.amount:.2f}</td>
              <td>{html.escape(e.narration)}</td>
              <td>{html.escape(e.confidence)}</td>
              <td>{html.escape(e.needs_review)}</td>
            </tr>"""
    update_button = """
      <div class="table-actions">
        <button type="submit">Update XML with edited entries</button>
      </div>""" if ACTIVE_FILES else ""
    links = ""
    if run_dir:
        rel = run_dir.name
        links = f"""
        <div class="downloads">
          <a href="/runs/{rel}/review_entries.csv">Review CSV</a>
          <a href="/runs/{rel}/required_masters.xml">Required Masters XML</a>
          <a href="/runs/{rel}/update_bank_opening.xml">Update Bank Opening</a>
          <a href="/runs/{rel}/tallyprime_import.json">Tally JSON</a>
          <a href="/runs/{rel}/tallyprime_import.xml">Tally XML</a>
          <a href="/runs/{rel}/reconciliation_summary.csv">Reconciliation</a>
          <a href="/runs/{rel}/raw_extracts.json">Raw extracts</a>
        </div>"""
    file_rows = ""
    for file_id, item in ACTIVE_FILES.items():
        file_rows += f"""
        <tr>
          <td>{html.escape(item["filename"])}</td>
          <td class="num">{len(item["entries"])}</td>
          <td>
            <form action="/delete" method="post" class="inline-form">
              <input type="hidden" name="file_id" value="{html.escape(file_id)}">
              <button class="danger" type="submit">Delete</button>
            </form>
          </td>
        </tr>"""
    clear_form = ""
    if ACTIVE_FILES:
        clear_form = """
        <form action="/clear" method="post" class="inline-form">
          <button class="danger" type="submit">Clear batch</button>
        </form>"""
    body = f"""<!doctype html>
<html lang="en">
<head>
  <meta charset="utf-8">
  <meta name="viewport" content="width=device-width, initial-scale=1">
  <title>TallyPrime Entry Prep Bot</title>
  <style>
    :root {{ color-scheme: light; font-family: "Segoe UI", Arial, sans-serif; }}
    * {{ box-sizing: border-box; }}
    body {{ margin: 0; background: #f4f6f8; color: #1f2937; }}
    main {{ max-width: 1200px; margin: 0 auto; padding: 32px 24px 40px; }}
    header {{ display: flex; justify-content: space-between; gap: 18px; align-items: flex-start; margin-bottom: 24px; }}
    nav {{ display: flex; gap: 10px; flex-wrap: wrap; }}
    nav a {{ color: #174ea6; text-decoration: none; font-weight: 700; padding: 10px 14px; border-radius: 999px; background: #e8f0fe; }}
    nav a.active {{ background: #174ea6; color: #fff; }}
    h1 {{ font-size: 32px; margin: 0 0 6px; letter-spacing: 0; }}
    h2 {{ margin: 0 0 14px; font-size: 18px; }}
    p {{ margin: 0; color: #5f6368; line-height: 1.5; }}
    .panel {{ background: #fff; border: 1px solid #d9e0e7; border-radius: 16px; padding: 20px; margin-bottom: 20px; box-shadow: 0 10px 28px rgba(15, 23, 42, 0.06); }}
    form {{ display: grid; gap: 16px; }}
    .filters {{ display: grid; gap: 14px; grid-template-columns: repeat(auto-fit, minmax(190px, 1fr)); align-items: end; }}
    label {{ display: grid; gap: 7px; font-weight: 700; color: #243447; }}
    input, select, textarea {{ width: 100%; border: 1px solid #c9d2de; border-radius: 10px; padding: 11px 12px; font: inherit; background: #fff; color: #1f2937; }}
    input:focus, select:focus, textarea:focus {{ outline: 2px solid #d2e3fc; outline-offset: 0; border-color: #174ea6; }}
    input[type=file] {{ padding: 14px; border: 1px dashed #aab7c7; border-radius: 12px; background: #fafcff; }}
    .ledger-input {{ min-width: 150px; padding: 9px 10px; }}
    .date-text-input {{ min-width: 180px; }}
    .checkline {{ display: flex; align-items: center; gap: 8px; font-weight: 700; }}
    .checkline input {{ width: auto; }}
    button {{ width: fit-content; border: 0; border-radius: 10px; background: #1967d2; color: #fff; padding: 11px 18px; font-weight: 700; cursor: pointer; box-shadow: 0 6px 16px rgba(25, 103, 210, 0.22); }}
    button:hover {{ background: #1557b0; }}
    .danger {{ background: #c5221f; padding: 9px 13px; box-shadow: none; }}
    .danger:hover {{ background: #a50e0e; }}
    .inline-form {{ display: inline; }}
    .table-actions {{ display: flex; justify-content: flex-end; margin: 0 0 12px; }}
    .bulk-actions, .search-actions {{ display: flex; flex-wrap: wrap; align-items: end; gap: 12px; background: #f8fafc; border: 1px solid #e3e7ed; border-radius: 14px; padding: 14px; margin: 0 0 12px; }}
    .bulk-actions label, .search-actions label {{ display: grid; gap: 4px; font-size: 12px; color: #5f6368; text-transform: uppercase; }}
    .bulk-actions input, .bulk-actions select {{ min-width: 180px; padding: 9px 10px; }}
    .search-actions input {{ min-width: 360px; padding: 9px 10px; }}
    .bulk-count, .search-count {{ font-size: 13px; color: #5f6368; padding: 0 4px 8px; }}
    .message {{ color: #0b6b35; font-weight: 700; margin-bottom: 14px; padding: 12px 14px; background: #e6f4ea; border: 1px solid #b7dfc3; border-radius: 12px; }}
    .downloads {{ display: flex; flex-wrap: wrap; gap: 10px; margin-top: 14px; }}
    .downloads a {{ color: #174ea6; background: #eef3fe; text-decoration: none; padding: 10px 12px; border-radius: 999px; font-weight: 600; }}
    .table-wrap {{ overflow: auto; border: 1px solid #e3e7ed; border-radius: 14px; background: #fff; }}
    .review-scroll-top {{ overflow-x: auto; overflow-y: hidden; border: 1px solid #e3e7ed; border-bottom: 0; border-radius: 14px 14px 0 0; background: #fff; height: 18px; }}
    .review-scroll-inner {{ height: 1px; min-width: 900px; }}
    .review-table-wrap {{ max-height: 68vh; border-radius: 0 0 14px 14px; }}
    table {{ width: 100%; border-collapse: collapse; background: #fff; font-size: 14px; }}
    .review-table {{ min-width: 1900px; }}
    th, td {{ border-bottom: 1px solid #e8edf3; padding: 11px 12px; text-align: left; vertical-align: top; }}
    th {{ background: #f7f9fc; font-size: 12px; text-transform: uppercase; color: #5f6368; letter-spacing: 0.04em; }}
    .review-table th {{ position: sticky; top: 0; z-index: 1; }}
    .num {{ text-align: right; font-variant-numeric: tabular-nums; }}
    .small-input {{ width: 130px; min-width: 130px; padding: 9px 10px; }}
    .amount-input {{ width: 130px; min-width: 130px; padding: 9px 10px; text-align: right; }}
    .narration-input {{ width: 280px; min-width: 280px; padding: 9px 10px; }}
    .note {{ font-size: 13px; color: #5f6368; margin-top: 10px; }}
  </style>
</head>
<body>
  <main>
    <header>
      <div>
        <h1>TallyPrime Entry Prep Bot</h1>
        <p>Upload bills and bank statements, review extracted entries, then import the checked file into TallyPrime.</p>
      </div>
      <nav><a href="/bills">Bills</a><a class="active" href="/">Entries</a><a href="/cash">Cash</a><a href="/xml-updater">XML updater</a><a href="/setup">Company setup</a></nav>
    </header>
    <section class="panel">
      {"<div class='message'>" + html.escape(message) + "</div>" if message else ""}
      <form action="/upload" method="post" enctype="multipart/form-data">
        <input type="file" name="files" multiple accept=".csv,.xlsx,.xls,.txt,.pdf,.jpg,.jpeg,.png,.bmp,.tif,.tiff,.webp">
        <div class="filters">
          <label>Bank ledger name
            <input name="bank_ledger" placeholder="Exact Tally bank ledger name" required>
          </label>
          <label>Date format
            <select name="date_format" id="entryDateFormat">{date_options}</select>
          </label>
          <label>From date
            <input class="date-text-input" type="text" name="date_from" id="dateFromInput" placeholder="{date_placeholder}" inputmode="numeric">
          </label>
          <label>To date
            <input class="date-text-input" type="text" name="date_to" id="dateToInput" placeholder="{date_placeholder}" inputmode="numeric">
          </label>
          <label>PDF password (optional)
            <input type="password" name="pdf_password" placeholder="Only for protected PDFs" autocomplete="off">
          </label>
        </div>
        <label class="checkline">
          <input type="checkbox" name="append_batch" value="yes">
          Add to current batch
        </label>
        <button type="submit">Process files</button>
      </form>
      <p class="note">Best inputs: bank CSV/XLSX and text-based PDF bills. Scanned PDFs/photos need OCR and will be marked for review.</p>
      <p class="note">Choose the date format before processing if the source file uses DD-MM-YYYY, MM-DD-YYYY, YYYY-MM-DD, DD-YYYY-MM, MM-YYYY-DD, or YYYY-DD-MM consistently.</p>
      <p class="note">Use the same selected format in From date and To date filters.</p>
      <p class="note">After editing party ledgers, click Update XML. If a typed party ledger is new in Tally, import Required Masters XML once before importing Tally XML.</p>
      {links}
      <p class="note"><a href="/cleanup/cleanup_bad_ledgers.xml">Download cleanup for old bad ledgers</a></p>
    </section>
    <section class="panel">
      <h2>Uploaded files</h2>
      {clear_form}
      <div class="table-wrap">
        <table>
          <thead><tr><th>File</th><th>Entries</th><th>Action</th></tr></thead>
          <tbody>{file_rows or "<tr><td colspan='3'>No files in the current batch.</td></tr>"}</tbody>
        </table>
      </div>
    </section>
    <section>
      <form action="/update_entries" method="post">
        {update_button}
        <div class="search-actions">
          <label>Search entries
            <input id="entrySearch" placeholder="Search by source, voucher no., party, ledger, amount, narration, date">
          </label>
          <div id="entrySearchCount" class="search-count">Showing all rows</div>
        </div>
        <div class="bulk-actions">
          <label>Bulk column
            <select id="entryBulkColumn">
              <option value="party_ledger">Party ledger</option>
              <option value="debit_ledger">Debit ledger</option>
              <option value="credit_ledger">Credit ledger</option>
              <option value="voucher_type">Voucher type</option>
              <option value="voucher_number">Voucher no.</option>
              <option value="date">Date</option>
              <option value="amount">Amount</option>
              <option value="narration">Narration</option>
              <option value="needs_review">Review</option>
            </select>
          </label>
          <label>New value
            <input id="entryBulkValue" placeholder="Value for selected rows">
          </label>
          <button type="button" id="entryApplyBulk">Apply to selected</button>
          <div id="entrySelectedCount" class="bulk-count">0 rows selected</div>
        </div>
        <div class="bulk-actions">
          <label>Find in selected column
            <input id="entryReplaceFind" placeholder="Word or text to change">
          </label>
          <label>Replace with
            <input id="entryReplaceValue" placeholder="New word or text">
          </label>
          <button type="button" id="entryApplyReplace">Replace in selected rows</button>
          <div id="entryReplaceStatus" class="bulk-count">Choose a column above and check the required rows</div>
        </div>
        <div class="review-scroll-top" data-sync-scroll="entryReview"><div class="review-scroll-inner"></div></div>
        <div class="table-wrap review-table-wrap" data-sync-scroll="entryReview">
          <table class="review-table">
            <thead>
              <tr><th><input type="checkbox" id="entrySelectAllRows" aria-label="Select all rows"></th><th>Source</th><th>Voucher No.</th><th>Voucher</th><th>Date</th><th>Party ledger</th><th>Debit ledger</th><th>Credit ledger</th><th>Amount</th><th>Narration</th><th>Confidence</th><th>Review</th></tr>
            </thead>
            <tbody>{rows_html or "<tr><td colspan='12'>No entries processed yet.</td></tr>"}</tbody>
          </table>
        </div>
      </form>
    </section>
  </main>
  <script>
    (() => {{
      const formatSelect = document.getElementById("entryDateFormat");
      const fromInput = document.getElementById("dateFromInput");
      const toInput = document.getElementById("dateToInput");
      const placeholders = {{
        auto: "dd-mm-yyyy / mm-dd-yyyy / yyyy-mm-dd",
        dmy: "dd-mm-yyyy",
        mdy: "mm-dd-yyyy",
        ymd: "yyyy-mm-dd",
        dym: "dd-yyyy-mm",
        myd: "mm-yyyy-dd",
        ydm: "yyyy-dd-mm"
      }};
      const syncDateFilterPlaceholders = () => {{
        const selected = formatSelect ? formatSelect.value : "auto";
        const placeholder = placeholders[selected] || placeholders.auto;
        if (fromInput) fromInput.placeholder = placeholder;
        if (toInput) toInput.placeholder = placeholder;
      }};
      if (formatSelect) {{
        formatSelect.addEventListener("change", syncDateFilterPlaceholders);
      }}
      syncDateFilterPlaceholders();
      document.querySelectorAll(".review-scroll-top").forEach((topScroll) => {{
        const key = topScroll.dataset.syncScroll;
        const tableWrap = document.querySelector(`.review-table-wrap[data-sync-scroll="${{key}}"]`);
        const inner = topScroll.querySelector(".review-scroll-inner");
        const table = tableWrap ? tableWrap.querySelector("table") : null;
        if (!tableWrap || !inner || !table) return;
        const syncWidth = () => {{ inner.style.width = `${{table.scrollWidth}}px`; }};
        syncWidth();
        window.addEventListener("resize", syncWidth);
        topScroll.addEventListener("scroll", () => {{ tableWrap.scrollLeft = topScroll.scrollLeft; }});
        tableWrap.addEventListener("scroll", () => {{ topScroll.scrollLeft = tableWrap.scrollLeft; }});
      }});
      const entrySearch = document.getElementById("entrySearch");
      const entrySearchCount = document.getElementById("entrySearchCount");
      const entrySelectAllRows = document.getElementById("entrySelectAllRows");
      const entrySelectedCount = document.getElementById("entrySelectedCount");
      const entryRows = () => Array.from(document.querySelectorAll(".entry-row"));
      const entryChecks = () => Array.from(document.querySelectorAll(".entry-row-check"));
      const visibleEntryChecks = () => entryRows()
        .filter((row) => row.style.display !== "none")
        .map((row) => row.querySelector(".entry-row-check"))
        .filter(Boolean);
      const normalizeEntrySearchText = (value) => String(value || "").toLocaleLowerCase().replace(/\s+/g, " ").trim();
      const refreshEntrySearchIndex = (row) => {{
        const parts = [row.dataset.search || "", row.textContent || ""];
        row.querySelectorAll("input, textarea, select").forEach((field) => {{
          parts.push(field.value || "");
          if (field.tagName === "SELECT" && field.selectedOptions.length) {{
            parts.push(field.selectedOptions[0].text || "");
          }}
        }});
        row.dataset.searchIndex = normalizeEntrySearchText(parts.join(" "));
      }};
      const entryQueryMatches = (row, query) => {{
        if (!query) return true;
        const index = row.dataset.searchIndex || "";
        return query.split(" ").filter(Boolean).every((term) => index.includes(term));
      }};
      entryRows().forEach((row) => {{
        row.dataset.searchIndex = normalizeEntrySearchText(row.dataset.search || "");
      }});
      const syncEntrySearch = () => {{
        const query = normalizeEntrySearchText(entrySearch && entrySearch.value ? entrySearch.value : "");
        let visible = 0;
        entryRows().forEach((row) => {{
          const match = entryQueryMatches(row, query);
          const display = match ? "" : "none";
          if (row.style.display !== display) row.style.display = display;
          if (match) visible += 1;
        }});
        if (entrySearchCount) {{
          entrySearchCount.textContent = query
            ? `${{visible}} matching row${{visible === 1 ? "" : "s"}}`
            : `${{visible}} row${{visible === 1 ? "" : "s"}} shown`;
        }}
        syncEntrySelection();
      }};
      const syncEntrySelection = () => {{
        const checks = entryChecks();
        const selected = checks.filter((check) => check.checked).length;
        const visibleChecks = visibleEntryChecks();
        const visibleSelected = visibleChecks.filter((check) => check.checked).length;
        if (entrySelectedCount) {{
          entrySelectedCount.textContent = `${{selected}} row${{selected === 1 ? "" : "s"}} selected`;
        }}
        if (entrySelectAllRows) {{
          entrySelectAllRows.checked = visibleChecks.length > 0 && visibleSelected === visibleChecks.length;
          entrySelectAllRows.indeterminate = visibleSelected > 0 && visibleSelected < visibleChecks.length;
        }}
      }};
      let entrySearchTimer = null;
      if (entrySearch) {{
        entrySearch.addEventListener("input", () => {{
          window.clearTimeout(entrySearchTimer);
          entrySearchTimer = window.setTimeout(syncEntrySearch, 90);
        }});
      }}
      const entryEditForm = document.querySelector('form[action="/update_entries"]');
      if (entryEditForm) {{
        entryEditForm.addEventListener("input", (event) => {{
          if (event.target === entrySearch) return;
          const row = event.target.closest(".entry-row");
          if (row) refreshEntrySearchIndex(row);
        }});
      }}
      if (entrySelectAllRows) {{
        entrySelectAllRows.addEventListener("change", () => {{
          visibleEntryChecks().forEach((check) => {{ check.checked = entrySelectAllRows.checked; }});
          syncEntrySelection();
        }});
      }}
      entryChecks().forEach((check) => check.addEventListener("change", syncEntrySelection));
      const entryApplyBulk = document.getElementById("entryApplyBulk");
      if (entryApplyBulk) {{
        entryApplyBulk.addEventListener("click", () => {{
          const column = document.getElementById("entryBulkColumn").value;
          const value = document.getElementById("entryBulkValue").value;
          entryChecks().filter((check) => check.checked).forEach((check) => {{
            const row = check.closest("tr");
            const input = row ? row.querySelector(`[name$=":${{column}}"]`) : null;
            if (input) {{
              input.value = value;
              input.dispatchEvent(new Event("input", {{ bubbles: true }}));
            }}
          }});
          syncEntrySearch();
          syncEntrySelection();
        }});
      }}
      const replaceLiteral = (value, findText, replacement) => {{
        const source = String(value || "");
        const needle = String(findText || "").toLowerCase();
        if (!needle) return [source, 0];
        const lowerSource = source.toLowerCase();
        const parts = [];
        let position = 0;
        let count = 0;
        let foundAt = lowerSource.indexOf(needle, position);
        while (foundAt !== -1) {{
          parts.push(source.slice(position, foundAt), replacement);
          position = foundAt + needle.length;
          count += 1;
          foundAt = lowerSource.indexOf(needle, position);
        }}
        parts.push(source.slice(position));
        return [parts.join(""), count];
      }};
      const entryApplyReplace = document.getElementById("entryApplyReplace");
      if (entryApplyReplace) {{
        entryApplyReplace.addEventListener("click", () => {{
          const column = document.getElementById("entryBulkColumn").value;
          const findText = document.getElementById("entryReplaceFind").value;
          const replacement = document.getElementById("entryReplaceValue").value;
          const status = document.getElementById("entryReplaceStatus");
          const selected = entryChecks().filter((check) => check.checked);
          if (!findText) {{
            if (status) status.textContent = "Enter the word or text to find";
            return;
          }}
          if (!selected.length) {{
            if (status) status.textContent = "Select at least one row";
            return;
          }}
          let replacements = 0;
          let affectedRows = 0;
          selected.forEach((check) => {{
            const row = check.closest("tr");
            const input = row ? row.querySelector(`[name$=":${{column}}"]`) : null;
            if (!input) return;
            const [updated, count] = replaceLiteral(input.value, findText, replacement);
            if (count) {{
              input.value = updated;
              input.dispatchEvent(new Event("input", {{ bubbles: true }}));
              replacements += count;
              affectedRows += 1;
            }}
          }});
          if (status) status.textContent = `${{replacements}} replacement${{replacements === 1 ? "" : "s"}} in ${{affectedRows}} selected row${{affectedRows === 1 ? "" : "s"}}`;
          syncEntrySearch();
          syncEntrySelection();
        }});
      }}
      syncEntrySearch();
      syncEntrySelection();
    }})();
  </script>
</body>
</html>"""
    return body.encode("utf-8")


def render_bill_page(message: str = "", run_dir: Path | None = None) -> bytes:
    if run_dir is None:
        run_dir = BILL_LAST_RUN_DIR
    date_options = date_format_options(current_date_parse_mode())
    charge_ledgers = all_bill_charge_ledgers()
    charge_headers = "".join(f"<th>{html.escape(ledger)}</th>" for ledger in charge_ledgers)
    rows_html = ""
    for file_id, item in BILL_FILES.items():
        for index, e in enumerate(item["entries"]):
            prefix = f"bill:{file_id}:{index}"
            item_amount_total = round(sum(float(row.get("amount", 0) or 0) for row in e.inventory_items), 2)
            taxable_charge_total = round(sum(charge_amount(e, ledger) for ledger in charge_ledgers if ledger.strip().lower() != "round off"), 2)
            amount_display = e.amount
            charge_inputs = ""
            for charge_index, ledger in enumerate(charge_ledgers):
                charge_inputs += f"""
              <td><input class="amount-input" name="{prefix}:charge_amount:{charge_index}" value="{charge_amount(e, ledger):.2f}"><input type="hidden" name="{prefix}:charge_ledger:{charge_index}" value="{html.escape(ledger)}"><input type="hidden" name="{prefix}:charge_hsn:{charge_index}" value="{html.escape(charge_hsn(e, ledger))}"></td>"""
            rows_html += f"""
            <tr class="bill-entry-row">
              <td><input type="checkbox" class="row-check" aria-label="Select row"></td>
              <td>{html.escape(e.source_file)}</td>
              <td><textarea class="item-name-input" name="{prefix}:item_names" spellcheck="false">{html.escape(format_item_column(e, "name"))}</textarea></td>
              <td><textarea class="item-small-input" name="{prefix}:item_hsns" spellcheck="false">{html.escape(format_item_column(e, "hsn"))}</textarea></td>
              <td><textarea class="item-small-input" name="{prefix}:item_quantities" spellcheck="false">{html.escape(format_item_column(e, "quantity"))}</textarea></td>
              <td><textarea class="item-small-input" name="{prefix}:item_rates" spellcheck="false">{html.escape(format_item_column(e, "rate"))}</textarea></td>
              <td><textarea class="item-small-input num-textarea" name="{prefix}:item_amounts" spellcheck="false">{html.escape(format_item_column(e, "amount"))}</textarea></td>
{charge_inputs}
              <td><input class="small-input" name="{prefix}:voucher_number" value="{html.escape(bill_number_from_entry(e))}"></td>
              <td><input class="small-input" name="{prefix}:voucher_type" value="{html.escape(e.voucher_type)}"></td>
              <td><input class="small-input date-text-input" type="text" inputmode="numeric" placeholder="{date_format_placeholder(current_date_parse_mode())}" name="{prefix}:date" value="{html.escape(display_date(e.date))}"></td>
              <td><input class="ledger-input" name="{prefix}:party_ledger" value="{html.escape(e.party_ledger)}"></td>
              <td><input class="ledger-input" name="{prefix}:debit_ledger" value="{html.escape(e.debit_ledger)}"></td>
              <td><input class="ledger-input" name="{prefix}:credit_ledger" value="{html.escape(e.credit_ledger)}"></td>
              <td><input class="amount-input" name="{prefix}:amount" value="{amount_display:.2f}"></td>
              <td><input class="amount-input" name="{prefix}:cgst_amount" value="{e.cgst_amount:.2f}"></td>
              <td><input class="amount-input" name="{prefix}:sgst_amount" value="{e.sgst_amount:.2f}"></td>
              <td><input class="amount-input" name="{prefix}:igst_amount" value="{e.igst_amount:.2f}"></td>
              <td><input class="amount-input" name="{prefix}:total_amount" value="{(e.total_amount or e.amount):.2f}"></td>
              <td><input class="ledger-input" name="{prefix}:narration" value="{html.escape(e.narration)}"></td>
              <td>{html.escape(e.needs_review)}</td>
            </tr>"""
    file_rows = ""
    for file_id, item in BILL_FILES.items():
        file_rows += f"""
        <tr>
          <td>{html.escape(item["filename"])}</td>
          <td class="num">{len(item["entries"])}</td>
          <td>
            <form action="/bill_delete" method="post" class="inline-form">
              <input type="hidden" name="file_id" value="{html.escape(file_id)}">
              <button class="danger" type="submit">Delete</button>
            </form>
          </td>
        </tr>"""
    clear_form = """
      <form action="/bill_clear" method="post" class="inline-form">
        <button class="danger" type="submit">Clear bills</button>
      </form>""" if BILL_FILES else ""
    update_button = """
      <div class="table-actions">
        <button type="submit">Update XML with edited bill entries</button>
      </div>""" if BILL_FILES else ""
    links = ""
    if run_dir:
        links = """
        <div class="downloads">
          <a href="/runs/{rel}/review_entries.csv">Review CSV</a>
          <a href="/runs/{rel}/1_import_masters.xml">1. Import Masters XML</a>
          <a href="/runs/{rel}/1A_update_party_gstin.xml">1A. Update Party GSTIN</a>
          <a href="/runs/{rel}/gstin_update_check.csv">GSTIN Update Check</a>
          <a href="/runs/{rel}/tallyprime_import.json">Tally JSON</a>
          <a href="/runs/{rel}/2_import_vouchers.xml">2. Import Vouchers XML</a>
          <a href="/runs/{rel}/import_match_summary.txt">Import match summary</a>
          <a href="/runs/{rel}/source_vs_xml_check.csv">Source vs XML check</a>
          <a href="/runs/{rel}/raw_extracts.json">Raw extracts</a>
          <a href="/runs/{rel}/import_steps.txt">Import steps</a>
        </div>""".replace("{rel}", run_dir.name)
    body = f"""<!doctype html>
<html lang="en">
<head>
  <meta charset="utf-8">
  <meta name="viewport" content="width=device-width, initial-scale=1">
  <title>TallyPrime Bill Parser</title>
  <style>
    :root {{ color-scheme: light; font-family: "Segoe UI", Arial, sans-serif; }}
    * {{ box-sizing: border-box; }}
    body {{ margin: 0; background: #f4f6f8; color: #1f2937; }}
    main {{ max-width: 1440px; margin: 0 auto; padding: 32px 24px 40px; }}
    header {{ display: flex; justify-content: space-between; gap: 18px; align-items: flex-start; margin-bottom: 24px; }}
    nav {{ display: flex; gap: 10px; flex-wrap: wrap; }}
    nav a {{ color: #174ea6; text-decoration: none; font-weight: 700; padding: 10px 14px; border-radius: 999px; background: #e8f0fe; }}
    nav a.active {{ background: #174ea6; color: #fff; }}
    h1 {{ font-size: 32px; margin: 0 0 6px; letter-spacing: 0; }}
    h2 {{ margin: 0 0 14px; font-size: 18px; }}
    p {{ margin: 0; color: #5f6368; line-height: 1.5; }}
    .panel {{ background: #fff; border: 1px solid #d9e0e7; border-radius: 16px; padding: 20px; margin-bottom: 20px; box-shadow: 0 10px 28px rgba(15, 23, 42, 0.06); }}
    .split-panels {{ display: grid; grid-template-columns: repeat(auto-fit, minmax(340px, 1fr)); gap: 18px; align-items: start; }}
    .subpanel {{ display: grid; gap: 14px; padding: 18px; border: 1px solid #e3e7ed; border-radius: 16px; background: linear-gradient(180deg, #fbfdff 0%, #ffffff 100%); min-height: 100%; }}
    .subpanel h2 {{ margin: 0; font-size: 18px; }}
    form {{ display: grid; gap: 16px; }}
    .filters {{ display: grid; gap: 14px; grid-template-columns: repeat(auto-fit, minmax(220px, 1fr)); }}
    label {{ display: grid; gap: 7px; font-weight: 700; color: #243447; }}
    input, select, textarea {{ width: 100%; border: 1px solid #c9d2de; border-radius: 10px; padding: 11px 12px; font: inherit; background: #fff; color: #1f2937; }}
    input:focus, select:focus, textarea:focus {{ outline: 2px solid #d2e3fc; outline-offset: 0; border-color: #174ea6; }}
    input[type=file] {{ padding: 14px; border: 1px dashed #aab7c7; border-radius: 12px; background: #fafcff; }}
    button {{ width: fit-content; border: 0; border-radius: 10px; background: #1967d2; color: #fff; padding: 11px 18px; font-weight: 700; cursor: pointer; box-shadow: 0 6px 16px rgba(25, 103, 210, 0.22); }}
    button:hover {{ background: #1557b0; }}
    .danger {{ background: #c5221f; padding: 9px 13px; box-shadow: none; }}
    .danger:hover {{ background: #a50e0e; }}
    .inline-form {{ display: inline; }}
    .message {{ color: #0b6b35; font-weight: 700; margin-bottom: 14px; padding: 12px 14px; background: #e6f4ea; border: 1px solid #b7dfc3; border-radius: 12px; }}
    .downloads {{ display: flex; flex-wrap: wrap; gap: 10px; margin-top: 14px; }}
    .downloads a {{ color: #174ea6; background: #eef3fe; text-decoration: none; padding: 10px 12px; border-radius: 999px; font-weight: 600; }}
    .table-actions {{ display: flex; justify-content: flex-end; margin: 0 0 12px; }}
    .bulk-actions, .search-actions {{ display: flex; flex-wrap: wrap; align-items: end; gap: 12px; background: #f8fafc; border: 1px solid #e3e7ed; border-radius: 14px; padding: 14px; margin: 0 0 12px; }}
    .bulk-actions label, .search-actions label {{ display: grid; gap: 4px; font-size: 12px; color: #5f6368; text-transform: uppercase; }}
    .bulk-actions input, .bulk-actions select {{ min-width: 180px; padding: 9px 10px; }}
    .search-actions input {{ min-width: 320px; padding: 9px 10px; }}
    .bulk-count, .search-count {{ font-size: 13px; color: #5f6368; padding: 0 4px 8px; }}
    .table-wrap {{ overflow: auto; border: 1px solid #e3e7ed; border-radius: 14px; background: #fff; }}
    .review-scroll-top {{ overflow-x: auto; overflow-y: hidden; border: 1px solid #e3e7ed; border-bottom: 0; border-radius: 14px 14px 0 0; background: #fff; height: 18px; }}
    .review-scroll-inner {{ height: 1px; min-width: 900px; }}
    .review-table-wrap {{ max-height: 68vh; border-radius: 0 0 14px 14px; }}
    table {{ width: 100%; min-width: {2400 + (160 * len(charge_ledgers))}px; border-collapse: collapse; background: #fff; font-size: 14px; }}
    th, td {{ border-bottom: 1px solid #e8edf3; padding: 9px 10px; text-align: left; vertical-align: top; }}
    th {{ background: #f7f9fc; font-size: 12px; text-transform: uppercase; color: #5f6368; letter-spacing: 0.04em; position: sticky; top: 0; z-index: 1; }}
    .ledger-input {{ min-width: 150px; padding: 9px 10px; }}
    .small-input {{ width: 120px; min-width: 120px; padding: 9px 10px; }}
    .amount-input {{ width: 120px; min-width: 120px; padding: 9px 10px; text-align: right; }}
    .item-name-input {{ width: 280px; min-height: 116px; padding: 8px 9px; font: 13px/1.55 Consolas, monospace; resize: vertical; overflow: auto; white-space: pre; }}
    .item-small-input {{ width: 150px; min-height: 116px; padding: 8px 9px; font: 13px/1.55 Consolas, monospace; resize: vertical; overflow: auto; white-space: pre; }}
    .num-textarea {{ text-align: right; }}
    .num {{ text-align: right; font-variant-numeric: tabular-nums; }}
    .note {{ font-size: 13px; color: #5f6368; margin-top: 10px; }}
  </style>
</head>
<body>
  <main>
    <header>
      <div>
        <h1>TallyPrime Bill Parser</h1>
        <p>Upload bills, edit voucher and ledger details, then import the generated XML into TallyPrime.</p>
      </div>
      <nav><a class="active" href="/bills">Bills</a><a href="/">Entries</a><a href="/cash">Cash</a><a href="/xml-updater">XML updater</a><a href="/setup">Company setup</a></nav>
    </header>
    <section class="panel">
      {"<div class='message'>" + html.escape(message) + "</div>" if message else ""}
      <div class="split-panels">
        <div class="subpanel">
          <h2>Computer-generated bills</h2>
          <form action="/bill_upload" method="post" enctype="multipart/form-data">
            <input type="file" name="files" multiple accept=".txt,.pdf,.jpg,.jpeg,.png,.bmp,.tif,.tiff,.webp,.csv,.xlsx,.xls">
            <div class="filters">
              <label>Default entry type
                <select name="entry_type">
                  <option value="purchase">Purchase bill</option>
                  <option value="purchase_return">Purchase return (Debit Note)</option>
                  <option value="sale">Sale bill</option>
                  <option value="sales_return">Sales return (Credit Note)</option>
                  <option value="expense">Expense</option>
                  <option value="asset">Asset purchase</option>
                </select>
              </label>
              <label>Date format
                <select name="date_format">{date_options}</select>
              </label>
            </div>
            <button type="submit">Parse bill files</button>
          </form>
          <p class="note">Accepts PDF, photos, PNG/JPG, text, CSV, XLSX, and XLS. Excel and CSV files use the same full bill-processing pipeline.</p>
          <p class="note">Choose the date format before processing if the bill uses DD-MM-YYYY, MM-DD-YYYY, YYYY-MM-DD, DD-YYYY-MM, MM-YYYY-DD, or YYYY-DD-MM consistently.</p>
          <p class="note">In Tally, import 1. Import Masters XML as Masters, then import 2. Import Vouchers XML as Transactions/Vouchers.</p>
        </div>
      </div>
      {links}
    </section>
    <section class="panel">
      <h2>Uploaded bills</h2>
      {clear_form}
      <div class="table-wrap">
        <table>
          <thead><tr><th>File</th><th>Entries</th><th>Action</th></tr></thead>
          <tbody>{file_rows or "<tr><td colspan='3'>No bills in the current batch.</td></tr>"}</tbody>
        </table>
      </div>
    </section>
    <section>
      <form action="/update_bills" method="post">
        {update_button}
        <div class="search-actions">
          <label>Search entries
            <input id="billSearch" placeholder="Search by source, party, item, bill no., amount, narration, HSN, quantity">
          </label>
          <div id="searchCount" class="search-count">Showing all rows</div>
        </div>
        <div class="bulk-actions">
          <label>Bulk column
            <select id="bulkColumn">
              <option value="item_names">Item name</option>
              <option value="item_hsns">HSN/SAC</option>
              <option value="item_quantities">Quantity</option>
              <option value="item_rates">Rate</option>
              <option value="item_amounts">Item amount</option>
              <option value="party_ledger">Party ledger</option>
              <option value="debit_ledger">Debit ledger</option>
              <option value="credit_ledger">Credit ledger</option>
              <option value="voucher_type">Voucher type</option>
              <option value="voucher_number">Voucher no.</option>
              <option value="date">Date</option>
              <option value="amount">Amount</option>
              <option value="cgst_amount">CGST</option>
              <option value="sgst_amount">SGST</option>
              <option value="igst_amount">IGST</option>
              <option value="total_amount">Total amount</option>
              <option value="narration">Narration</option>
            </select>
          </label>
          <label>New value
            <input id="bulkValue" placeholder="Value for selected rows">
          </label>
          <button type="button" id="applyBulk">Apply to selected</button>
          <div id="selectedCount" class="bulk-count">0 rows selected</div>
        </div>
        <div class="bulk-actions">
          <label>Find in selected column
            <input id="billReplaceFind" placeholder="Word or text to change">
          </label>
          <label>Replace with
            <input id="billReplaceValue" placeholder="New word or text">
          </label>
          <button type="button" id="billApplyReplace">Replace in selected rows</button>
          <div id="billReplaceStatus" class="bulk-count">Choose a column above and check the required rows</div>
        </div>
        <div class="review-scroll-top" data-sync-scroll="billReview"><div class="review-scroll-inner"></div></div>
        <div class="table-wrap review-table-wrap" data-sync-scroll="billReview">
          <table class="review-table">
            <thead>
              <tr><th><input type="checkbox" id="selectAllRows" aria-label="Select all rows"></th><th>Source</th><th>Item Name</th><th>HSN/SAC</th><th>Quantity</th><th>Rate</th><th>Item Amount</th>{charge_headers}<th>Voucher No.</th><th>Voucher</th><th>Date</th><th>Party ledger</th><th>Debit ledger</th><th>Credit ledger</th><th>Amount</th><th>CGST</th><th>SGST</th><th>IGST</th><th>Total Amount</th><th>Narration</th><th>Review</th></tr>
            </thead>
            <tbody>{rows_html or f"<tr><td colspan='{20 + len(charge_ledgers)}'>No bill entries processed yet.</td></tr>"}</tbody>
          </table>
        </div>
      </form>
    </section>
  </main>
  <script>
    const billSearch = document.getElementById("billSearch");
    const searchCount = document.getElementById("searchCount");
    const selectAllRows = document.getElementById("selectAllRows");
    const rowChecks = () => Array.from(document.querySelectorAll(".row-check"));
    const entryRows = () => Array.from(document.querySelectorAll(".bill-entry-row"));
    const visibleRowChecks = () => entryRows()
      .filter((row) => row.style.display !== "none")
      .map((row) => row.querySelector(".row-check"))
      .filter(Boolean);
    const selectedCount = document.getElementById("selectedCount");
    const normalizeBillSearchText = (value) => String(value || "").toLocaleLowerCase().replace(/\s+/g, " ").trim();
    const refreshBillSearchIndex = (row) => {{
      const parts = [row.dataset.search || "", row.textContent || ""];
      row.querySelectorAll("input, textarea, select").forEach((field) => {{
        parts.push(field.value || "");
        if (field.tagName === "SELECT" && field.selectedOptions.length) {{
          parts.push(field.selectedOptions[0].text || "");
        }}
      }});
      row.dataset.searchIndex = normalizeBillSearchText(parts.join(" "));
    }};
    const billQueryMatches = (row, query) => {{
      if (!query) return true;
      const index = row.dataset.searchIndex || "";
      return query.split(" ").filter(Boolean).every((term) => index.includes(term));
    }};
    entryRows().forEach(refreshBillSearchIndex);
    document.querySelectorAll(".review-scroll-top").forEach((topScroll) => {{
      const key = topScroll.dataset.syncScroll;
      const tableWrap = document.querySelector(`.review-table-wrap[data-sync-scroll="${{key}}"]`);
      const inner = topScroll.querySelector(".review-scroll-inner");
      const table = tableWrap ? tableWrap.querySelector("table") : null;
      if (!tableWrap || !inner || !table) return;
      const syncWidth = () => {{ inner.style.width = `${{table.scrollWidth}}px`; }};
      syncWidth();
      window.addEventListener("resize", syncWidth);
      topScroll.addEventListener("scroll", () => {{ tableWrap.scrollLeft = topScroll.scrollLeft; }});
      tableWrap.addEventListener("scroll", () => {{ topScroll.scrollLeft = tableWrap.scrollLeft; }});
    }});
    const syncSearchState = () => {{
      const query = normalizeBillSearchText(billSearch && billSearch.value ? billSearch.value : "");
      const rows = entryRows();
      let visible = 0;
      rows.forEach((row) => {{
        const match = billQueryMatches(row, query);
        const display = match ? "" : "none";
        if (row.style.display !== display) row.style.display = display;
        if (match) visible += 1;
      }});
      if (searchCount) {{
        searchCount.textContent = query
          ? `${{visible}} matching row${{visible === 1 ? "" : "s"}}`
          : `${{visible}} row${{visible === 1 ? "" : "s"}} shown`;
      }}
      syncSelectionState();
    }};
    const syncSelectionState = () => {{
      const checks = rowChecks();
      const selected = checks.filter((check) => check.checked).length;
      const visibleChecks = visibleRowChecks();
      const visibleSelected = visibleChecks.filter((check) => check.checked).length;
      if (selectedCount) {{
        selectedCount.textContent = `${{selected}} row${{selected === 1 ? "" : "s"}} selected`;
      }}
      if (selectAllRows) {{
        selectAllRows.checked = visibleChecks.length > 0 && visibleSelected === visibleChecks.length;
        selectAllRows.indeterminate = visibleSelected > 0 && visibleSelected < visibleChecks.length;
      }}
    }};
    if (selectAllRows) {{
      selectAllRows.addEventListener("change", () => {{
        visibleRowChecks().forEach((check) => {{ check.checked = selectAllRows.checked; }});
        syncSelectionState();
      }});
    }}
    let billSearchTimer = null;
    if (billSearch) {{
      billSearch.addEventListener("input", () => {{
        window.clearTimeout(billSearchTimer);
        billSearchTimer = window.setTimeout(syncSearchState, 90);
      }});
    }}
    const billEditForm = document.querySelector('form[action="/update_bills"]');
    if (billEditForm) {{
      billEditForm.addEventListener("input", (event) => {{
        if (event.target === billSearch) return;
        const row = event.target.closest(".bill-entry-row");
        if (row) refreshBillSearchIndex(row);
      }});
    }}
    rowChecks().forEach((check) => check.addEventListener("change", syncSelectionState));
    const applyBulk = document.getElementById("applyBulk");
    if (applyBulk) {{
      applyBulk.addEventListener("click", () => {{
        const column = document.getElementById("bulkColumn").value;
        const value = document.getElementById("bulkValue").value;
        const selected = rowChecks().filter((check) => check.checked);
        selected.forEach((check) => {{
          const row = check.closest("tr");
          const input = row ? row.querySelector(`[name$=":${{column}}"]`) : null;
          if (input) {{
            input.value = value;
            input.dispatchEvent(new Event("input", {{ bubbles: true }}));
          }}
        }});
        syncSearchState();
        syncSelectionState();
      }});
    }}
    const replaceLiteral = (value, findText, replacement) => {{
      const source = String(value || "");
      const needle = String(findText || "").toLowerCase();
      if (!needle) return [source, 0];
      const lowerSource = source.toLowerCase();
      const parts = [];
      let position = 0;
      let count = 0;
      let foundAt = lowerSource.indexOf(needle, position);
      while (foundAt !== -1) {{
        parts.push(source.slice(position, foundAt), replacement);
        position = foundAt + needle.length;
        count += 1;
        foundAt = lowerSource.indexOf(needle, position);
      }}
      parts.push(source.slice(position));
      return [parts.join(""), count];
    }};
    const billApplyReplace = document.getElementById("billApplyReplace");
    if (billApplyReplace) {{
      billApplyReplace.addEventListener("click", () => {{
        const column = document.getElementById("bulkColumn").value;
        const findText = document.getElementById("billReplaceFind").value;
        const replacement = document.getElementById("billReplaceValue").value;
        const status = document.getElementById("billReplaceStatus");
        const selected = rowChecks().filter((check) => check.checked);
        if (!findText) {{
          if (status) status.textContent = "Enter the word or text to find";
          return;
        }}
        if (!selected.length) {{
          if (status) status.textContent = "Select at least one row";
          return;
        }}
        let replacements = 0;
        let affectedRows = 0;
        selected.forEach((check) => {{
          const row = check.closest("tr");
          const input = row ? row.querySelector(`[name$=":${{column}}"]`) : null;
          if (!input) return;
          const [updated, count] = replaceLiteral(input.value, findText, replacement);
          if (count) {{
            input.value = updated;
            input.dispatchEvent(new Event("input", {{ bubbles: true }}));
            replacements += count;
            affectedRows += 1;
          }}
        }});
        if (status) status.textContent = `${{replacements}} replacement${{replacements === 1 ? "" : "s"}} in ${{affectedRows}} selected row${{affectedRows === 1 ? "" : "s"}}`;
        syncSearchState();
        syncSelectionState();
      }});
    }}
    syncSearchState();
    syncSelectionState();
  </script>
</body>
</html>"""
    return body.encode("utf-8")


def render_cash_page(
    message: str = "",
    run_dir: Path | None = None,
    is_error: bool = False,
    query: str = "",
    page: int = 1,
) -> bytes:
    if run_dir is None:
        run_dir = CASH_LAST_RUN_DIR
    cash_entries = active_cash_entries()
    payment_count = sum(entry.voucher_type == "Payment" for entry in cash_entries)
    receipt_count = sum(entry.voucher_type == "Receipt" for entry in cash_entries)
    missing_date_count = sum(not normalize_date(entry.date) for entry in cash_entries)
    ready_count = len(cash_entries) - missing_date_count
    dated_values = sorted(normalize_date(entry.date) for entry in cash_entries if normalize_date(entry.date))
    period_html = ""
    if dated_values:
        period_html = (
            '<div class="period-note"><strong>Tally period required:</strong> '
            f'Press F2 in Tally and set From {human_date(dated_values[0])} '
            f'To {human_date(dated_values[-1])} to see every imported cash voucher.</div>'
        )
    query_text = query.strip()
    query_key = query_text.lower()
    row_records: list[tuple[str, int, Entry, str]] = []
    for file_id, item in CASH_FILES.items():
        for index, entry in enumerate(item["entries"]):
            search_text = " ".join([
                entry.source_file, entry.voucher_type, entry.date, entry.party_ledger,
                f"{entry.amount:.2f}", entry.narration,
            ]).lower()
            if query_key and query_key not in search_text:
                continue
            row_records.append((file_id, index, entry, search_text))
    page_size = 100
    total_pages = max(1, (len(row_records) + page_size - 1) // page_size)
    current_page = min(max(int(page or 1), 1), total_pages)
    page_start = (current_page - 1) * page_size
    page_records = row_records[page_start:page_start + page_size]
    rows_html = ""
    for file_id, index, entry, search_text in page_records:
        prefix = f"cash:{file_id}:{index}"
        payment_selected = " selected" if entry.voucher_type == "Payment" else ""
        receipt_selected = " selected" if entry.voucher_type == "Receipt" else ""
        source_label = entry.source_file.rsplit(" / ", 1)[-1]
        status = "Ready" if normalize_date(entry.date) else "Date required"
        status_class = "ready" if status == "Ready" else "missing"
        rows_html += f"""
        <tr class="cash-row" data-search="{html.escape(search_text)}">
          <td><input type="checkbox" class="cash-check" aria-label="Select cash row"></td>
          <td title="{html.escape(entry.source_file)}">{html.escape(source_label)}</td>
          <td><select name="{prefix}:voucher_type"><option value="Payment"{payment_selected}>Payment</option><option value="Receipt"{receipt_selected}>Receipt</option></select></td>
          <td><input name="{prefix}:date" value="{html.escape(display_date(entry.date))}" placeholder="{date_format_placeholder(current_date_parse_mode())}"></td>
          <td><input name="{prefix}:party_ledger" value="{html.escape(entry.party_ledger)}"></td>
          <td><input name="{prefix}:party_head" value="{html.escape(entry.party_head)}" placeholder="Auto"></td>
          <td><input class="num" name="{prefix}:amount" value="{entry.amount:.2f}"></td>
          <td><input name="{prefix}:narration" value="{html.escape(entry.narration)}"></td>
          <td><span class="status {status_class}">{status}</span></td>
        </tr>"""
    pagination_parts: list[str] = []
    if current_page > 1:
        pagination_parts.append(f'<a href="/cash?{urlencode({"q": query_text, "page": current_page - 1})}">Previous</a>')
    pagination_parts.append(f'<span>Page {current_page} of {total_pages} · {len(row_records)} matching entries</span>')
    if current_page < total_pages:
        pagination_parts.append(f'<a href="/cash?{urlencode({"q": query_text, "page": current_page + 1})}">Next</a>')
    pagination_html = '<div class="pagination">' + ''.join(pagination_parts) + '</div>'
    file_rows = ""
    for file_id, item in CASH_FILES.items():
        file_rows += f"""
        <tr><td>{html.escape(item['filename'])}</td><td>{len(item['entries'])}</td><td>
          <form action="/cash_delete" method="post" class="inline"><input type="hidden" name="file_id" value="{html.escape(file_id)}"><button class="danger" type="submit">Delete</button></form>
        </td></tr>"""
    links = ""
    if run_dir:
        rel = html.escape(run_dir.name)
        links = f"""
        <div class="downloads">
          <a href="/runs/{rel}/review_entries.csv">Review CSV</a>
          <a href="/runs/{rel}/1_import_masters.xml">1. Import Masters XML</a>
          <a href="/runs/{rel}/2_import_vouchers.xml">2. Import Cash Vouchers XML</a>
          <a href="/runs/{rel}/import_steps.txt">Import steps</a>
          <a href="/runs/{rel}/raw_extracts.json">Raw extracts</a>
        </div>"""
    receipt_only_html = ""
    if CASH_RECEIPT_RUN_DIR:
        receipt_rel = html.escape(CASH_RECEIPT_RUN_DIR.name)
        receipt_only_html = f"""
        <div class="receipt-only">
          <div><strong>Already imported the payments?</strong><p>Use these files to add only the newly dated receipts without importing the payments again.</p></div>
          <a href="/runs/{receipt_rel}/1_import_masters.xml">Receipt Masters</a>
          <a href="/runs/{receipt_rel}/2_import_vouchers.xml">Receipt-only XML</a>
        </div>"""
    clear_button = '<form action="/cash_clear" method="post" class="inline"><button class="danger" type="submit">Clear cash batch</button></form>' if CASH_FILES else ""
    update_button = '<button type="submit">Save changes and update XML</button>' if CASH_FILES else ""
    missing_date_form = ""
    if missing_date_count:
        missing_date_form = f"""
        <form action="/cash_apply_date" method="post" class="date-fix">
          <div><strong>{missing_date_count} receipts need a date</strong><p>Choose one date to apply to every undated receipt.</p></div>
          <input type="date" name="undated_receipts_date" required aria-label="Date for undated receipts">
          <button type="submit">Apply date</button>
        </form>"""
    summary_html = ""
    if cash_entries:
        summary_html = f"""
        <div class="summary">
          <div><span>Total extracted</span><strong>{len(cash_entries)}</strong></div>
          <div><span>Payments</span><strong>{payment_count}</strong></div>
          <div><span>Receipts</span><strong>{receipt_count}</strong></div>
          <div><span>Ready in XML</span><strong>{ready_count}</strong></div>
        </div>"""
    message_class = "message error" if is_error else "message"
    message_html = f'<div class="{message_class}">{html.escape(message)}</div>' if message else ""
    body = f"""<!doctype html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<title>TallyPrime Cash Bot</title>
<style>
:root {{ color-scheme: light; font-family: "Segoe UI", Arial, sans-serif; }}
* {{ box-sizing: border-box; }} body {{ margin:0; background:#f4f6f8; color:#1f2937; }}
main {{ max-width:1440px; margin:0 auto; padding:32px 24px 40px; }} header {{ display:flex; justify-content:space-between; gap:18px; align-items:flex-start; margin-bottom:24px; }}
nav {{ display:flex; gap:10px; flex-wrap:wrap; }} nav a {{ color:#174ea6; text-decoration:none; font-weight:700; padding:10px 14px; border-radius:999px; background:#e8f0fe; }} nav a.active {{ background:#174ea6; color:#fff; }}
h1 {{ margin:0 0 6px; font-size:32px; }} h2 {{ margin:0 0 14px; font-size:18px; }} p {{ margin:0; color:#5f6368; line-height:1.5; }}
.panel {{ background:#fff; border:1px solid #d9e0e7; border-radius:12px; padding:20px; margin-bottom:20px; box-shadow:0 10px 28px rgba(15,23,42,.06); }}
.message {{ color:#0b6b35; font-weight:700; margin-bottom:14px; padding:12px 14px; background:#e6f4ea; border:1px solid #b7dfc3; border-radius:10px; }} .message.error {{ color:#a50e0e; background:#fce8e6; border-color:#f2b8b5; }}
form {{ display:grid; gap:14px; }} .upload-form {{ display:flex; gap:12px; align-items:end; flex-wrap:wrap; }} .upload-form label {{ flex:1 1 420px; }}
label {{ display:grid; gap:7px; font-weight:700; color:#243447; }} input,select {{ width:100%; border:1px solid #c9d2de; border-radius:8px; padding:10px 11px; font:inherit; background:#fff; }} input[type=file] {{ padding:14px; border-style:dashed; background:#fafcff; }}
button {{ width:fit-content; border:0; border-radius:8px; background:#1967d2; color:#fff; padding:11px 18px; font-weight:700; cursor:pointer; }} .danger {{ background:#c5221f; padding:9px 13px; }} .inline {{ display:inline; }}
.toolbar {{ display:flex; gap:12px; align-items:end; justify-content:space-between; flex-wrap:wrap; margin-bottom:12px; }} .toolbar input {{ min-width:320px; }}
.table-wrap {{ overflow:auto; border:1px solid #e3e7ed; border-radius:10px; max-height:65vh; }} table {{ border-collapse:collapse; width:100%; }} .review-table {{ min-width:920px; }} th,td {{ border-bottom:1px solid #e5e7eb; padding:10px; text-align:left; vertical-align:top; }} th {{ position:sticky; top:0; background:#f7f9fc; z-index:1; }} td input,td select {{ min-width:120px; }} td .num {{ text-align:right; min-width:110px; }}
.downloads {{ display:flex; flex-wrap:wrap; gap:10px; margin-top:14px; }} .downloads a {{ color:#174ea6; background:#eef3fe; text-decoration:none; padding:10px 12px; border-radius:999px; font-weight:600; }}
.summary {{ display:grid; grid-template-columns:repeat(4,minmax(120px,1fr)); gap:10px; margin-top:18px; }} .summary div {{ border:1px solid #e3e7ed; border-radius:8px; padding:12px; background:#f8fafc; }} .summary span {{ display:block; color:#5f6368; font-size:12px; text-transform:uppercase; }} .summary strong {{ display:block; margin-top:4px; font-size:22px; }}
.date-fix {{ display:flex; align-items:center; gap:14px; margin-top:14px; padding:14px; border:1px solid #f6c26b; border-radius:8px; background:#fff8e8; }} .date-fix div {{ flex:1; }} .date-fix input {{ width:180px; }} .status {{ display:inline-block; padding:6px 8px; border-radius:6px; font-size:12px; font-weight:700; white-space:nowrap; }} .status.ready {{ color:#0b6b35; background:#e6f4ea; }} .status.missing {{ color:#9a4d00; background:#fff3cd; }}
.period-note {{ margin-top:14px; padding:12px 14px; border-left:4px solid #1967d2; background:#eef3fe; color:#243447; }}
.receipt-only {{ display:flex; align-items:center; gap:10px; flex-wrap:wrap; margin-top:14px; padding:14px; border:1px solid #b7dfc3; border-radius:8px; background:#e6f4ea; }} .receipt-only div {{ flex:1 1 320px; }} .receipt-only a {{ color:#174ea6; background:#fff; text-decoration:none; padding:10px 12px; border-radius:8px; font-weight:700; }}
.search-form {{ display:flex; gap:10px; align-items:end; flex-wrap:wrap; margin-bottom:14px; }} .search-form label {{ flex:1 1 320px; }} .search-form a,.pagination a {{ color:#174ea6; background:#eef3fe; text-decoration:none; padding:10px 13px; border-radius:8px; font-weight:700; }}
.pagination {{ display:flex; justify-content:center; align-items:center; gap:14px; flex-wrap:wrap; padding-top:14px; color:#5f6368; }}
.cash-tools {{ display:flex; gap:10px; align-items:end; flex-wrap:wrap; margin-bottom:14px; }} .cash-tools label {{ min-width:170px; }} .cash-tools input,.cash-tools select {{ min-width:0; }} .cash-tools span {{ align-self:center; }} .cash-check,#cash-select-all {{ width:18px; height:18px; min-width:18px; }}
.note {{ margin-top:10px; font-size:14px; }} @media(max-width:800px) {{ main {{ padding:20px 12px; }} header {{ flex-direction:column; }} .toolbar input {{ min-width:0; }} .summary {{ grid-template-columns:repeat(2,1fr); }} .date-fix,.upload-form {{ align-items:stretch; flex-direction:column; }} .date-fix input {{ width:100%; }} }}
</style></head><body><main>
<header><div><h1>TallyPrime Cash Bot</h1><p>Upload cash entries, review them, and generate TallyPrime XML.</p></div>
<nav><a href="/bills">Bills</a><a href="/">Entries</a><a class="active" href="/cash">Cash</a><a href="/xml-updater">XML updater</a><a href="/setup">Company setup</a></nav></header>
<section class="panel">{message_html}
  <form action="/cash_upload" method="post" enctype="multipart/form-data" class="upload-form">
    <label>Cash Excel<input type="file" name="files" multiple required accept=".csv,.xlsx,.xls"></label>
    <label>From date<input type="date" name="from_date"></label>
    <label>To date<input type="date" name="to_date"></label>
    <label>Default type<select name="default_cash_type"><option value="auto">Auto detect</option><option value="Payment">Payment</option><option value="Receipt">Receipt</option></select></label>
    <button type="submit">Upload and extract</button>
  </form>
  <p class="note">Payments and receipts are detected automatically from every relevant sheet. Date filtering checks every row, even when the Excel data is not sorted. Leave either date blank for an open-ended range. <a href="/cash_template.csv">Download template CSV</a></p>
  {summary_html}{period_html}{missing_date_form}{receipt_only_html}{links}
</section>
<section class="panel"><div class="toolbar"><h2>Uploaded cash files</h2>{clear_button}</div><div class="table-wrap"><table><thead><tr><th>File</th><th>Entries</th><th>Action</th></tr></thead><tbody>{file_rows or '<tr><td colspan="3">No cash files uploaded yet.</td></tr>'}</tbody></table></div></section>
<section class="panel">
  <form action="/cash" method="get" class="search-form">
    <label>Search entries<input name="q" value="{html.escape(query_text)}" placeholder="Search by party, date, amount, narration"></label>
    <button type="submit">Search</button>
    {'<a href="/cash">Clear</a>' if query_text else ''}
  </form>
  <form action="/cash_update" method="post">
    <div class="toolbar"><h2>Review cash entries</h2>{update_button}</div>
    <div class="cash-tools"><label>Bulk column<select id="cash-bulk-column"><option value="voucher_type">Type</option><option value="date">Date</option><option value="party_ledger">Party name</option><option value="party_head">Party head</option><option value="amount">Amount</option><option value="narration">Narration</option></select></label><label>New value<input id="cash-bulk-value" placeholder="Value for selected rows"><select id="cash-bulk-type"><option value="Payment">Payment</option><option value="Receipt">Receipt</option></select></label><button type="button" id="cash-bulk-apply">Apply to selected</button><span id="cash-selected-count">0 rows selected</span></div>
    <div class="cash-tools"><label>Find in selected column<input id="cash-replace-find" placeholder="Text to change"></label><label>Replace with<input id="cash-replace-with" placeholder="New text"></label><button type="button" id="cash-replace-apply">Replace in selected rows</button><span id="cash-replace-status"></span></div>
    <div class="table-wrap"><table class="review-table"><thead><tr><th><input type="checkbox" id="cash-select-all" aria-label="Select all rows on this page"></th><th>Sheet</th><th>Type</th><th>Date</th><th>Party name</th><th>Party head (Under)</th><th>Amount</th><th>Narration</th><th>Status</th></tr></thead><tbody>{rows_html or '<tr><td colspan="9">No matching cash entries.</td></tr>'}</tbody></table></div>
  </form>
  {pagination_html}
</section>
</main><script>
const cashChecks=()=>Array.from(document.querySelectorAll('.cash-check'));
const cashSelected=()=>cashChecks().filter(check=>check.checked);
const cashAll=document.getElementById('cash-select-all');
const cashBulkColumn=document.getElementById('cash-bulk-column'), cashBulkValue=document.getElementById('cash-bulk-value'), cashBulkType=document.getElementById('cash-bulk-type');
function cashToggleBulkValue() {{const isType=cashBulkColumn.value==='voucher_type';cashBulkType.hidden=!isType;cashBulkValue.hidden=isType;}}
cashBulkColumn.addEventListener('change',cashToggleBulkValue);cashToggleBulkValue();
function cashSync() {{const selected=cashSelected().length, total=cashChecks().length; document.getElementById('cash-selected-count').textContent=`${{selected}} row${{selected===1?'':'s'}} selected`; cashAll.checked=total>0&&selected===total; cashAll.indeterminate=selected>0&&selected<total;}}
cashAll.addEventListener('change',()=>{{cashChecks().forEach(check=>check.checked=cashAll.checked);cashSync();}});
cashChecks().forEach(check=>check.addEventListener('change',cashSync));
function cashInput(check) {{const row=check.closest('tr'),column=document.getElementById('cash-bulk-column').value;return row.querySelector(`[name$=":${{column}}"]`);}}
document.getElementById('cash-bulk-apply').addEventListener('click',()=>{{const value=cashBulkColumn.value==='voucher_type'?cashBulkType.value:cashBulkValue.value; cashSelected().forEach(check=>{{const input=cashInput(check);if(input) input.value=value;}});}});
document.getElementById('cash-replace-apply').addEventListener('click',()=>{{const find=document.getElementById('cash-replace-find').value, replacement=document.getElementById('cash-replace-with').value, status=document.getElementById('cash-replace-status');if(!find){{status.textContent='Enter text to find';return;}}let count=0;cashSelected().forEach(check=>{{const input=cashInput(check);if(!input)return;const source=input.value;const parts=source.toLowerCase().split(find.toLowerCase());if(parts.length>1){{let position=0;const segments=[];for(let i=0;i<parts.length-1;i++){{const at=source.toLowerCase().indexOf(find.toLowerCase(),position);segments.push(source.slice(position,at),replacement);position=at+find.length;}}segments.push(source.slice(position));input.value=segments.join('');count+=parts.length-1;}}}});status.textContent=`${{count}} replacement${{count===1?'':'s'}}`;}});
</script></body></html>"""
    return body.encode("utf-8")


def render_setup_page(message: str = "", run_dir: Path | None = None) -> bytes:
    links = ""
    if run_dir:
        rel = run_dir.name
        links = f"""
        <div class="downloads">
          <a href="/runs/{rel}/tallyprime_masters.xml">Masters XML</a>
          <a href="/runs/{rel}/company_setup.json">Setup JSON</a>
        </div>"""
    body = f"""<!doctype html>
<html lang="en">
<head>
  <meta charset="utf-8">
  <meta name="viewport" content="width=device-width, initial-scale=1">
  <title>TallyPrime Company Setup</title>
  <style>
    :root {{ color-scheme: light; font-family: "Segoe UI", Arial, sans-serif; }}
    * {{ box-sizing: border-box; }}
    body {{ margin: 0; background: #f4f6f8; color: #1f2937; }}
    main {{ max-width: 980px; margin: 0 auto; padding: 32px 24px 40px; }}
    header {{ display: flex; justify-content: space-between; gap: 18px; align-items: flex-start; margin-bottom: 24px; }}
    nav {{ display: flex; gap: 10px; flex-wrap: wrap; }}
    nav a {{ color: #174ea6; text-decoration: none; font-weight: 700; padding: 10px 14px; border-radius: 999px; background: #e8f0fe; }}
    nav a.active {{ background: #174ea6; color: #fff; }}
    h1 {{ font-size: 32px; margin: 0 0 6px; letter-spacing: 0; }}
    p {{ margin: 0; color: #5f6368; line-height: 1.5; }}
    .panel {{ background: #fff; border: 1px solid #d9e0e7; border-radius: 16px; padding: 20px; margin-bottom: 20px; box-shadow: 0 10px 28px rgba(15, 23, 42, 0.06); }}
    form {{ display: grid; gap: 16px; }}
    label {{ display: grid; gap: 7px; font-weight: 700; color: #243447; }}
    input, textarea {{ width: 100%; border: 1px solid #c9d2de; border-radius: 10px; padding: 11px 12px; font: inherit; background: #fff; color: #1f2937; }}
    input:focus, textarea:focus {{ outline: 2px solid #d2e3fc; outline-offset: 0; border-color: #174ea6; }}
    textarea {{ min-height: 84px; resize: vertical; }}
    button {{ width: fit-content; border: 0; border-radius: 10px; background: #1967d2; color: #fff; padding: 11px 18px; font-weight: 700; cursor: pointer; box-shadow: 0 6px 16px rgba(25, 103, 210, 0.22); }}
    button:hover {{ background: #1557b0; }}
    .message {{ color: #0b6b35; font-weight: 700; margin-bottom: 14px; padding: 12px 14px; background: #e6f4ea; border: 1px solid #b7dfc3; border-radius: 12px; }}
    .downloads {{ display: flex; flex-wrap: wrap; gap: 10px; margin-top: 14px; }}
    .downloads a {{ color: #174ea6; background: #eef3fe; text-decoration: none; padding: 10px 12px; border-radius: 999px; font-weight: 600; }}
    .note {{ font-size: 13px; color: #5f6368; margin-top: 10px; }}
  </style>
</head>
<body>
  <main>
    <header>
      <div>
        <h1>TallyPrime Company Setup</h1>
        <p>Create the basic ledger masters file, then import it into the company opened in TallyPrime.</p>
      </div>
      <nav><a href="/bills">Bills</a><a href="/">Entries</a><a href="/cash">Cash</a><a href="/xml-updater">XML updater</a><a class="active" href="/setup">Company setup</a></nav>
    </header>
    <section class="panel">
      {"<div class='message'>" + html.escape(message) + "</div>" if message else ""}
      <form action="/setup" method="post">
        <label>Company name
          <input name="company_name" value="My Company" required>
        </label>
        <label>Bank ledger name
          <input name="bank_ledger" value="HDFC Bank" required>
        </label>
        <label>Supplier ledgers, comma separated
          <textarea name="supplier_ledgers" placeholder="ABC Traders, XYZ Suppliers"></textarea>
        </label>
        <label>Customer ledgers, comma separated
          <textarea name="customer_ledgers" placeholder="Customer One, Customer Two"></textarea>
        </label>
        <button type="submit">Create masters file</button>
      </form>
      <p class="note">TallyPrime still needs one company open before importing masters. This file creates Bank, Purchase, Sundry Creditor, and Sundry Debtor ledgers automatically.</p>
      {links}
    </section>
  </main>
</body>
</html>"""
    return body.encode("utf-8")


def parse_multipart(body: bytes, content_type: str) -> tuple[list[tuple[str, bytes]], dict[str, str]]:
    marker = "boundary="
    if marker not in content_type:
        return [], {}
    boundary = ("--" + content_type.split(marker, 1)[1]).encode()
    files = []
    fields: dict[str, str] = {}
    for part in body.split(boundary):
        if b"Content-Disposition" not in part:
            continue
        header, _, data = part.partition(b"\r\n\r\n")
        disposition = header.decode("utf-8", errors="ignore")
        name_match = re.search(r'name="([^"]*)"', disposition)
        if not name_match:
            continue
        payload = data.rstrip(b"\r\n-")
        filename_match = re.search(r'filename="([^"]*)"', disposition)
        if filename_match is not None:
            if not filename_match.group(1):
                continue
            filename = Path(filename_match.group(1)).name
            files.append((filename, payload))
        else:
            fields[name_match.group(1)] = payload.decode("utf-8", errors="ignore").strip()
    return files, fields


def xml_local_name(tag: str) -> str:
    return tag.rsplit("}", 1)[-1]


def xml_direct_child(parent: ET.Element, name: str) -> ET.Element | None:
    for child in list(parent):
        if xml_local_name(child.tag) == name:
            return child
    return None


def xml_child_tag(parent: ET.Element, name: str) -> str:
    if parent.tag.startswith("{"):
        return f"{{{parent.tag[1:].split('}', 1)[0]}}}{name}"
    return name


def xml_child_text(parent: ET.Element, name: str) -> str:
    child = xml_direct_child(parent, name)
    return (child.text or "").strip() if child is not None else ""


def xml_ensure_child(parent: ET.Element, name: str, after: str = "") -> ET.Element:
    existing = xml_direct_child(parent, name)
    if existing is not None:
        return existing
    new_child = ET.Element(xml_child_tag(parent, name))
    children = list(parent)
    if after:
        for index, child in enumerate(children):
            if xml_local_name(child.tag) == after:
                parent.insert(index + 1, new_child)
                return new_child
    parent.append(new_child)
    return new_child


def xml_set_child_text(parent: ET.Element, name: str, value: str, after: str = "") -> None:
    xml_ensure_child(parent, name, after).text = value


def xml_voucher_elements(tree: ET.ElementTree) -> list[ET.Element]:
    return [node for node in tree.getroot().iter() if xml_local_name(node.tag) == "VOUCHER"]


def xml_voucher_ledger_nodes(voucher: ET.Element) -> list[ET.Element]:
    nodes: list[ET.Element] = []
    for node in voucher.iter():
        if xml_local_name(node.tag) not in {"ALLLEDGERENTRIES.LIST", "LEDGERENTRIES.LIST", "ACCOUNTINGALLOCATIONS.LIST"}:
            continue
        if xml_direct_child(node, "LEDGERNAME") is not None and xml_direct_child(node, "AMOUNT") is not None:
            nodes.append(node)
    return nodes


def xml_ledger_amount(node: ET.Element) -> Decimal:
    try:
        return xml_signed_decimal(xml_child_text(node, "AMOUNT"))
    except ValueError:
        return Decimal("0")


def xml_editor_voucher_view(voucher: ET.Element) -> dict[str, object]:
    ledger_nodes = xml_voucher_ledger_nodes(voucher)
    amounts = [xml_ledger_amount(node) for node in ledger_nodes]
    names = [xml_child_text(node, "LEDGERNAME") for node in ledger_nodes]
    party = xml_child_text(voucher, "PARTYLEDGERNAME")
    party_index = next((index for index, name in enumerate(names) if party and name == party), None)
    debit_index = next((index for index, amount in enumerate(amounts) if amount < 0), None)
    credit_index = next((index for index, amount in enumerate(amounts) if amount > 0), None)
    if party_index is not None:
        party_amount = amounts[party_index]
        opposite = [
            index for index, amount in enumerate(amounts)
            if index != party_index and amount * party_amount < 0
        ]
        non_tax_opposite = [
            index for index in opposite
            if not re.search(r"\b(?:CGST|SGST|IGST|CESS)\b", names[index], re.I)
        ]
        counter_index = (non_tax_opposite or opposite or [None])[0]
        if party_amount < 0:
            debit_index = party_index
            if counter_index is not None:
                credit_index = counter_index
        elif party_amount > 0:
            credit_index = party_index
            if counter_index is not None:
                debit_index = counter_index
    visible_amount = Decimal("0")
    if party_index is not None:
        visible_amount = abs(amounts[party_index])
    elif amounts:
        visible_amount = max(abs(amount) for amount in amounts)
    return {
        "ledger_nodes": ledger_nodes,
        "amounts": amounts,
        "party_index": party_index,
        "debit_index": debit_index,
        "credit_index": credit_index,
        "debit_ledger": names[debit_index] if debit_index is not None else "",
        "credit_ledger": names[credit_index] if credit_index is not None else "",
        "amount": visible_amount,
    }


def xml_signed_decimal(value: str) -> Decimal:
    text = str(value or "").strip().replace(",", "")
    negative = text.startswith("(") and text.endswith(")")
    if negative:
        text = text[1:-1].strip()
    text = re.sub(r"[^0-9.+-]", "", text)
    if not text or text in {"+", "-", ".", "+.", "-."}:
        raise ValueError("amount is blank or invalid")
    try:
        amount = Decimal(text)
    except InvalidOperation as exc:
        raise ValueError(f"invalid amount '{value}'") from exc
    return -abs(amount) if negative else amount


def xml_decimal_text(amount: Decimal) -> str:
    return f"{amount.quantize(Decimal('0.01')):.2f}"


def xml_set_ledger_amount(node: ET.Element, amount: Decimal) -> None:
    old_amount = xml_child_text(node, "AMOUNT")
    amount_text = xml_decimal_text(amount)
    xml_set_child_text(node, "AMOUNT", amount_text)
    for child in list(node):
        if xml_local_name(child.tag) != "BILLALLOCATIONS.LIST":
            continue
        allocation_amount = xml_direct_child(child, "AMOUNT")
        if allocation_amount is not None and (allocation_amount.text or "").strip() == old_amount:
            allocation_amount.text = amount_text
    deemed = xml_direct_child(node, "ISDEEMEDPOSITIVE")
    if deemed is not None:
        deemed.text = "Yes" if amount < 0 else "No"
    last_deemed = xml_direct_child(node, "ISLASTDEEMEDPOSITIVE")
    if last_deemed is not None:
        last_deemed.text = "Yes" if amount < 0 else "No"


def xml_editor_rows(tree: ET.ElementTree) -> list[dict[str, object]]:
    rows: list[dict[str, object]] = []
    for index, voucher in enumerate(xml_voucher_elements(tree)):
        voucher_view = xml_editor_voucher_view(voucher)
        voucher_type = xml_child_text(voucher, "VOUCHERTYPENAME") or voucher.attrib.get("VCHTYPE", "")
        rows.append({
            "index": index,
            "voucher_number": xml_child_text(voucher, "VOUCHERNUMBER"),
            "voucher_type": voucher_type,
            "date": xml_child_text(voucher, "DATE"),
            "party_ledger": xml_child_text(voucher, "PARTYLEDGERNAME"),
            "debit_ledger": voucher_view["debit_ledger"],
            "credit_ledger": voucher_view["credit_ledger"],
            "amount": voucher_view["amount"],
            "narration": xml_child_text(voucher, "NARRATION"),
        })
    return rows


def write_xml_editor_output() -> Path:
    tree = XML_EDITOR_STATE.get("tree")
    if not isinstance(tree, ET.ElementTree):
        raise ValueError("Upload a Tally voucher XML first.")
    original_name = str(XML_EDITOR_STATE.get("filename", "tally_vouchers.xml"))
    stem = re.sub(r"[^A-Za-z0-9._-]+", "_", Path(original_name).stem).strip("._") or "tally_vouchers"
    output_path = TMP_DIR / f"updated_{stem}.xml"
    ET.indent(tree, space="  ")
    tree.write(output_path, encoding="utf-8", xml_declaration=True, short_empty_elements=False)
    XML_EDITOR_STATE["output_path"] = output_path
    return output_path


def load_xml_editor_file(filename: str, data: bytes) -> int:
    if Path(filename).suffix.lower() != ".xml":
        raise ValueError("Select an XML file generated for TallyPrime.")
    if not data.strip():
        raise ValueError("The selected XML file is empty.")
    try:
        root = ET.fromstring(data)
    except ET.ParseError as exc:
        raise ValueError(f"The selected file is not valid XML: {exc}") from exc
    tree = ET.ElementTree(root)
    vouchers = xml_voucher_elements(tree)
    if not vouchers:
        raise ValueError("No VOUCHER records were found. Upload the voucher XML or a combined Tally XML, not a masters-only XML.")
    XML_EDITOR_STATE.clear()
    XML_EDITOR_STATE.update({"filename": Path(filename).name, "tree": tree, "revision": 0})
    write_xml_editor_output()
    return len(vouchers)


def update_xml_editor_from_form(form: dict[str, list[str]]) -> int:
    current_tree = XML_EDITOR_STATE.get("tree")
    if not isinstance(current_tree, ET.ElementTree):
        raise ValueError("Upload a Tally voucher XML first.")
    tree = copy.deepcopy(current_tree)
    vouchers = xml_voucher_elements(tree)
    updated = 0
    for index, voucher in enumerate(vouchers):
        prefix = f"xml:{index}:"
        if not any(key.startswith(prefix) for key in form):
            continue
        old_number = xml_child_text(voucher, "VOUCHERNUMBER")
        old_date = xml_child_text(voucher, "DATE")
        old_party = xml_child_text(voucher, "PARTYLEDGERNAME")
        old_voucher_type = xml_child_text(voucher, "VOUCHERTYPENAME") or voucher.attrib.get("VCHTYPE", "")
        old_narration = xml_child_text(voucher, "NARRATION")
        voucher_number = form.get(prefix + "voucher_number", [old_number])[0].strip()
        voucher_type = form.get(prefix + "voucher_type", [old_voucher_type])[0].strip()
        date_input = form.get(prefix + "date", [display_date(old_date)])[0].strip()
        party = form.get(prefix + "party_ledger", [old_party])[0].strip()
        narration = form.get(prefix + "narration", [old_narration])[0].strip()
        voucher_view = xml_editor_voucher_view(voucher)
        old_debit_ledger = str(voucher_view["debit_ledger"])
        old_credit_ledger = str(voucher_view["credit_ledger"])
        old_amount = Decimal(voucher_view["amount"])
        debit_ledger = form.get(prefix + "debit_ledger", [old_debit_ledger])[0].strip()
        credit_ledger = form.get(prefix + "credit_ledger", [old_credit_ledger])[0].strip()
        amount_text = form.get(prefix + "amount", [xml_decimal_text(old_amount)])[0].strip()

        normalized_date = normalize_date(date_input)
        if not normalized_date:
            raise ValueError(f"Row {index + 1}: date '{date_input}' is invalid.")
        if not voucher_type:
            raise ValueError(f"Row {index + 1}: voucher type cannot be blank.")
        if not party:
            raise ValueError(f"Row {index + 1}: party ledger cannot be blank.")
        if not debit_ledger or not credit_ledger:
            raise ValueError(f"Row {index + 1}: debit and credit ledgers cannot be blank.")
        amount = abs(xml_signed_decimal(amount_text))
        if amount <= 0:
            raise ValueError(f"Row {index + 1}: amount must be greater than zero.")

        number_changed = voucher_number != old_number
        type_changed = voucher_type != old_voucher_type
        date_changed = normalized_date != old_date
        party_changed = party != old_party
        narration_changed = narration != old_narration
        debit_changed = debit_ledger != old_debit_ledger
        credit_changed = credit_ledger != old_credit_ledger
        amount_changed = amount != old_amount
        if not any((number_changed, type_changed, date_changed, party_changed, narration_changed, debit_changed, credit_changed, amount_changed)):
            continue

        if number_changed:
            xml_set_child_text(voucher, "VOUCHERNUMBER", voucher_number, "VOUCHERTYPENAME")
        if type_changed:
            xml_set_child_text(voucher, "VOUCHERTYPENAME", voucher_type, "EFFECTIVEDATE")
            voucher.attrib["VCHTYPE"] = voucher_type
        if date_changed:
            xml_set_child_text(voucher, "DATE", normalized_date)
        if party_changed:
            xml_set_child_text(voucher, "PARTYLEDGERNAME", party, "REFERENCEDATE")
        if narration_changed:
            xml_set_child_text(voucher, "NARRATION", narration, "ISINVOICE")

        ledger_nodes = list(voucher_view["ledger_nodes"])
        debit_index = voucher_view["debit_index"]
        credit_index = voucher_view["credit_index"]
        party_index = voucher_view["party_index"]
        if debit_index is None or credit_index is None:
            raise ValueError(f"Row {index + 1}: Tally debit/credit allocations could not be identified.")

        if debit_changed:
            xml_set_child_text(ledger_nodes[int(debit_index)], "LEDGERNAME", debit_ledger)
        if credit_changed:
            xml_set_child_text(ledger_nodes[int(credit_index)], "LEDGERNAME", credit_ledger)
        if party_changed and party_index is not None:
            xml_set_child_text(ledger_nodes[int(party_index)], "LEDGERNAME", party)

        if amount_changed:
            amounts = list(voucher_view["amounts"])
            if party_index is not None:
                party_index = int(party_index)
                party_sign = Decimal("-1") if amounts[party_index] < 0 else Decimal("1")
                amounts[party_index] = party_sign * amount
                counter_index = int(credit_index) if party_sign < 0 else int(debit_index)
                other_total = sum(
                    (value for position, value in enumerate(amounts) if position not in {party_index, counter_index}),
                    Decimal("0"),
                )
                amounts[counter_index] = -(amounts[party_index] + other_total)
            else:
                amounts[int(debit_index)] = -amount
                amounts[int(credit_index)] = amount
            for node, ledger_amount in zip(ledger_nodes, amounts):
                xml_set_ledger_amount(node, ledger_amount)

        for node in voucher.iter():
            local_name = xml_local_name(node.tag)
            text = (node.text or "").strip()
            if old_number and number_changed and local_name in {"REFERENCE", "NAME"} and text == old_number:
                node.text = voucher_number
            if old_date and date_changed and local_name in {"EFFECTIVEDATE", "REFERENCEDATE"} and text == old_date:
                node.text = normalized_date
            if old_party and party_changed and local_name in {"BASICBASEPARTYNAME", "BASICBUYERNAME", "PARTYNAME"} and text == old_party:
                node.text = party
        updated += 1

    XML_EDITOR_STATE["tree"] = tree
    XML_EDITOR_STATE["revision"] = int(XML_EDITOR_STATE.get("revision", 0)) + 1
    write_xml_editor_output()
    return updated


def render_xml_editor_page(message: str = "", is_error: bool = False) -> bytes:
    tree = XML_EDITOR_STATE.get("tree")
    rows = xml_editor_rows(tree) if isinstance(tree, ET.ElementTree) else []
    filename = str(XML_EDITOR_STATE.get("filename", ""))
    revision = int(XML_EDITOR_STATE.get("revision", 0))
    rows_html = ""
    for row in rows:
        index = int(row["index"])
        prefix = f"xml:{index}"
        search_text = " ".join(str(row[key]) for key in ("voucher_number", "voucher_type", "date", "party_ledger", "debit_ledger", "credit_ledger", "amount", "narration"))
        rows_html += f"""
        <tr class="xml-row" data-search="{html.escape(search_text.lower())}">
          <td><input type="checkbox" class="xml-row-check" aria-label="Select voucher"></td>
          <td>{html.escape(filename)}</td>
          <td><input name="{prefix}:voucher_number" value="{html.escape(str(row['voucher_number']))}"></td>
          <td><input name="{prefix}:voucher_type" value="{html.escape(str(row['voucher_type']))}"></td>
          <td><input class="date-text-input" type="text" inputmode="numeric" placeholder="{date_format_placeholder(current_date_parse_mode())}" name="{prefix}:date" value="{html.escape(display_date(str(row['date'])))}"></td>
          <td><input class="party-input" name="{prefix}:party_ledger" value="{html.escape(str(row['party_ledger']))}"></td>
          <td><input class="ledger-input" name="{prefix}:debit_ledger" value="{html.escape(str(row['debit_ledger']))}"></td>
          <td><input class="ledger-input" name="{prefix}:credit_ledger" value="{html.escape(str(row['credit_ledger']))}"></td>
          <td><input class="amount-input" name="{prefix}:amount" value="{xml_decimal_text(Decimal(row['amount']))}"></td>
          <td><input class="narration-input" name="{prefix}:narration" value="{html.escape(str(row['narration']))}"></td>
        </tr>"""
    status = ""
    if filename:
        status = f"<strong>{html.escape(filename)}</strong><span>{len(rows)} vouchers</span><span>Revision {revision}</span>"
    message_class = "message error" if is_error else "message"
    message_html = f"<div class='{message_class}'>{html.escape(message)}</div>" if message else ""
    editor_html = ""
    if rows:
        editor_html = f"""
        <section class="panel status-line">{status}<a class="download" href="/xml-updater/download">Download updated XML</a></section>
        <form action="/xml_update" method="post" id="xmlEditForm">
          <section class="panel controls">
            <label>Search vouchers<input id="xmlSearch" placeholder="Voucher no., party, ledger, narration, amount"></label>
            <span id="xmlSearchCount">{len(rows)} vouchers shown</span>
          </section>
          <section class="panel controls">
            <label>Bulk column
              <select id="xmlBulkColumn">
                <option value="party_ledger">Party ledger</option>
                <option value="debit_ledger">Debit ledger</option>
                <option value="credit_ledger">Credit ledger</option>
                <option value="amount">Amount</option>
                <option value="voucher_type">Voucher type</option>
                <option value="date">Date</option>
                <option value="narration">Narration</option>
              </select>
            </label>
            <label>New value<input id="xmlBulkValue" placeholder="Value for selected vouchers"></label>
            <button type="button" id="xmlBulkApply">Apply to selected</button>
            <span id="xmlSelectedCount">0 selected</span>
          </section>
          <section class="panel controls">
            <label>Find in selected column<input id="xmlReplaceFind" placeholder="Word or text to change"></label>
            <label>Replace with<input id="xmlReplaceValue" placeholder="New word or text"></label>
            <button type="button" id="xmlApplyReplace">Replace in selected rows</button>
            <span id="xmlReplaceStatus">Choose a column above and check the required rows</span>
          </section>
          <div class="top-scroll" id="xmlTopScroll"><div></div></div>
          <div class="table-wrap" id="xmlTableWrap">
            <table>
              <thead><tr><th><input type="checkbox" id="xmlSelectAll" title="Select all visible vouchers"></th><th>Source</th><th>Voucher no.</th><th>Voucher</th><th>Date</th><th>Party ledger</th><th>Debit ledger</th><th>Credit ledger</th><th>Amount</th><th>Narration</th></tr></thead>
              <tbody>{rows_html}</tbody>
            </table>
          </div>
          <section class="panel save-bar"><span>Only the fields you change are updated. Other XML details remain untouched.</span><button type="submit">Update this XML</button></section>
        </form>"""
    body = f"""<!doctype html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<title>TallyPrime XML Updater</title>
<style>
:root {{ font-family: "Segoe UI", Arial, sans-serif; color: #1f2937; }} * {{ box-sizing: border-box; }}
body {{ margin: 0; background: #f4f6f8; }} main {{ max-width: 1500px; margin: 0 auto; padding: 30px 24px 44px; }}
header {{ display:flex; justify-content:space-between; gap:18px; align-items:flex-start; margin-bottom:22px; }} h1 {{ margin:0 0 6px; font-size:32px; }} h2 {{ margin:0 0 12px; font-size:18px; }} p {{ margin:0; color:#5f6368; line-height:1.5; }} .note {{ margin-top:10px; font-size:13px; }}
nav {{ display:flex; gap:8px; flex-wrap:wrap; }} nav a {{ color:#174ea6; background:#e8f0fe; text-decoration:none; padding:10px 14px; border-radius:999px; font-weight:700; }} nav a.active {{ background:#174ea6; color:white; }}
.panel {{ background:white; border:1px solid #d9e0e7; border-radius:12px; padding:18px; margin-bottom:16px; box-shadow:0 8px 22px rgba(15,23,42,.05); }}
.upload-form {{ display:flex; gap:14px; align-items:end; flex-wrap:wrap; }} label {{ display:grid; gap:6px; font-weight:700; }} input, select, textarea {{ border:1px solid #c9d2de; border-radius:8px; padding:10px 11px; font:inherit; background:white; }} input:focus, select:focus, textarea:focus {{ outline:2px solid #d2e3fc; border-color:#174ea6; }} input[type=file] {{ min-width:420px; border-style:dashed; background:#fafcff; }}
button, .download {{ border:0; border-radius:8px; background:#1967d2; color:white; padding:11px 17px; font-weight:700; cursor:pointer; text-decoration:none; }} button:hover, .download:hover {{ background:#1557b0; }} .danger {{ background:#c5221f; }}
.message {{ background:#e6f4ea; border:1px solid #b7dfc3; color:#0b6b35; padding:12px 14px; border-radius:10px; margin-bottom:16px; font-weight:700; }} .message.error {{ background:#fce8e6; border-color:#f2b8b5; color:#a50e0e; }}
.status-line, .controls, .save-bar {{ display:flex; gap:14px; align-items:end; flex-wrap:wrap; }} .status-line span {{ color:#5f6368; }} .status-line .download {{ margin-left:auto; }} .controls label {{ min-width:250px; }} .controls > span {{ color:#5f6368; padding-bottom:10px; }}
.top-scroll {{ overflow-x:auto; overflow-y:hidden; height:18px; border:1px solid #d9e0e7; border-bottom:0; background:white; }} .top-scroll div {{ height:1px; width:2200px; }}
.table-wrap {{ overflow:auto; max-height:68vh; border:1px solid #d9e0e7; background:white; }} table {{ width:100%; min-width:2200px; border-collapse:collapse; }} th, td {{ padding:10px; border-bottom:1px solid #e8edf3; text-align:left; vertical-align:top; }} th {{ position:sticky; top:0; background:#f7f9fc; color:#5f6368; text-transform:uppercase; font-size:12px; z-index:2; }} td input {{ width:170px; }} td input[type=checkbox], th input[type=checkbox] {{ width:auto; }} .party-input, .ledger-input {{ width:230px; }} .amount-input {{ width:140px; text-align:right; font-variant-numeric:tabular-nums; }} .narration-input {{ width:360px; }} .save-bar {{ justify-content:space-between; margin-top:16px; }}
@media (max-width:800px) {{ main {{ padding:20px 12px; }} header {{ display:block; }} nav {{ margin-top:14px; }} input[type=file] {{ min-width:280px; max-width:100%; }} }}
</style></head><body><main>
<header><div><h1>XML Updater</h1><p>Open an existing voucher XML, make further corrections, and download a new version without processing the source bills again.</p></div>
<nav><a href="/bills">Bills</a><a href="/">Entries</a><a href="/cash">Cash</a><a class="active" href="/xml-updater">XML updater</a><a href="/setup">Company setup</a></nav></header>
{message_html}
<section class="panel"><form class="upload-form" action="/xml_upload" method="post" enctype="multipart/form-data"><label>Existing Tally XML<input type="file" name="files" accept=".xml" required></label><button type="submit">Open XML</button></form><p style="margin-top:12px">Use <strong>2. Import Vouchers XML</strong> or a combined Tally XML. Masters and all unedited Tally fields are preserved.</p></section>
{editor_html}
</main>
<script>
const rows = () => Array.from(document.querySelectorAll('.xml-row'));
const checks = () => Array.from(document.querySelectorAll('.xml-row-check'));
const search = document.getElementById('xmlSearch'); const selectAll = document.getElementById('xmlSelectAll');
function visibleRows() {{ return rows().filter(row => row.style.display !== 'none'); }}
function refreshCounts() {{
  const visible = visibleRows(); const selected = visible.filter(row => row.querySelector('.xml-row-check').checked);
  const searchCount = document.getElementById('xmlSearchCount'); const selectedCount = document.getElementById('xmlSelectedCount');
  if (searchCount) searchCount.textContent = `${{visible.length}} vouchers shown`;
  if (selectedCount) selectedCount.textContent = `${{selected.length}} selected`;
  if (selectAll) {{ selectAll.checked = visible.length > 0 && selected.length === visible.length; selectAll.indeterminate = selected.length > 0 && selected.length < visible.length; }}
}}
function normalizeXmlSearchText(value) {{ return String(value || '').toLocaleLowerCase().replace(/\s+/g, ' ').trim(); }}
function refreshXmlSearchIndex(row) {{
  const current = Array.from(row.querySelectorAll('input,textarea,select')).map(el => {{
    if (el.tagName === 'SELECT' && el.selectedOptions.length) return `${{el.value || ''}} ${{el.selectedOptions[0].text || ''}}`;
    return el.value || '';
  }}).join(' ');
  row.dataset.searchIndex = normalizeXmlSearchText(`${{row.dataset.search || ''}} ${{row.textContent || ''}} ${{current}}`);
}}
function xmlQueryMatches(row, query) {{ return !query || query.split(' ').filter(Boolean).every(term => (row.dataset.searchIndex || '').includes(term)); }}
rows().forEach(row => {{ row.dataset.searchIndex = normalizeXmlSearchText(row.dataset.search || ''); }});
function filterRows() {{
  const query = normalizeXmlSearchText(search?.value || '');
  rows().forEach(row => {{ const display = xmlQueryMatches(row, query) ? '' : 'none'; if (row.style.display !== display) row.style.display = display; }});
  refreshCounts();
}}
let xmlSearchTimer = null;
if (search) search.addEventListener('input', () => {{ window.clearTimeout(xmlSearchTimer); xmlSearchTimer = window.setTimeout(filterRows, 90); }});
const xmlEditForm = document.getElementById('xmlEditForm');
if (xmlEditForm) xmlEditForm.addEventListener('input', event => {{ if (event.target === search) return; const row = event.target.closest('.xml-row'); if (row) refreshXmlSearchIndex(row); }});
if (selectAll) selectAll.addEventListener('change', () => {{ visibleRows().forEach(row => row.querySelector('.xml-row-check').checked = selectAll.checked); refreshCounts(); }});
checks().forEach(check => check.addEventListener('change', refreshCounts));
const bulkApply = document.getElementById('xmlBulkApply');
if (bulkApply) bulkApply.addEventListener('click', () => {{
  const column = document.getElementById('xmlBulkColumn').value; const value = document.getElementById('xmlBulkValue').value;
  visibleRows().filter(row => row.querySelector('.xml-row-check').checked).forEach(row => {{ const field = row.querySelector(`[name$=":${{column}}"]`); if (field) {{ field.value = value; field.dispatchEvent(new Event('input', {{bubbles:true}})); }} }}); filterRows();
}});
function replaceLiteral(value, findText, replacement) {{
  const source = String(value || ''); const needle = String(findText || '').toLowerCase();
  if (!needle) return [source, 0];
  const lowerSource = source.toLowerCase(); const parts = []; let position = 0; let count = 0; let foundAt = lowerSource.indexOf(needle, position);
  while (foundAt !== -1) {{ parts.push(source.slice(position, foundAt), replacement); position = foundAt + needle.length; count += 1; foundAt = lowerSource.indexOf(needle, position); }}
  parts.push(source.slice(position)); return [parts.join(''), count];
}}
const xmlApplyReplace = document.getElementById('xmlApplyReplace');
if (xmlApplyReplace) xmlApplyReplace.addEventListener('click', () => {{
  const column = document.getElementById('xmlBulkColumn').value; const findText = document.getElementById('xmlReplaceFind').value; const replacement = document.getElementById('xmlReplaceValue').value; const status = document.getElementById('xmlReplaceStatus');
  const selected = rows().filter(row => row.querySelector('.xml-row-check').checked);
  if (!findText) {{ if (status) status.textContent = 'Enter the word or text to find'; return; }}
  if (!selected.length) {{ if (status) status.textContent = 'Select at least one row'; return; }}
  let replacements = 0; let affectedRows = 0;
  selected.forEach(row => {{
    const field = row.querySelector(`[name$=":${{column}}"]`); if (!field) return;
    const [updated, count] = replaceLiteral(field.value, findText, replacement);
    if (count) {{ field.value = updated; field.dispatchEvent(new Event('input', {{bubbles:true}})); replacements += count; affectedRows += 1; }}
  }});
  if (status) status.textContent = `${{replacements}} replacement${{replacements === 1 ? '' : 's'}} in ${{affectedRows}} selected row${{affectedRows === 1 ? '' : 's'}}`;
  filterRows();
}});
const topScroll = document.getElementById('xmlTopScroll'); const tableWrap = document.getElementById('xmlTableWrap'); let syncing = false;
if (topScroll && tableWrap) {{ topScroll.firstElementChild.style.width = `${{tableWrap.scrollWidth}}px`; topScroll.addEventListener('scroll', () => {{ if (!syncing) {{ syncing=true; tableWrap.scrollLeft=topScroll.scrollLeft; syncing=false; }} }}); tableWrap.addEventListener('scroll', () => {{ if (!syncing) {{ syncing=true; topScroll.scrollLeft=tableWrap.scrollLeft; syncing=false; }} }}); }}
refreshCounts();
</script></body></html>"""
    return body.encode("utf-8")


class Handler(BaseHTTPRequestHandler):
    def do_GET(self) -> None:
        parsed = urlparse(self.path)
        if parsed.path == "/xml-updater/download":
            target = XML_EDITOR_STATE.get("output_path")
            if not isinstance(target, Path) or not target.is_file():
                self.send_error(404, "No updated XML is available")
                return
            original_name = str(XML_EDITOR_STATE.get("filename", "tally_vouchers.xml"))
            download_name = f"updated_{Path(original_name).stem}.xml"
            self.send_response(200)
            self.send_header("Content-Type", "application/xml; charset=utf-8")
            self.send_header("Content-Disposition", f'attachment; filename="{download_name}"')
            self.end_headers()
            self.wfile.write(target.read_bytes())
            return
        if parsed.path.startswith("/latest_export/"):
            target = (LATEST_EXPORT_DIR / parsed.path.removeprefix("/latest_export/")).resolve()
            if not str(target).startswith(str(LATEST_EXPORT_DIR.resolve())) or not target.is_file():
                self.send_error(404)
                return
            self.send_response(200)
            self.send_header("Content-Type", "application/octet-stream")
            self.send_header("Content-Disposition", f'attachment; filename="{target.name}"')
            self.end_headers()
            self.wfile.write(target.read_bytes())
            return
        if parsed.path.startswith("/runs/"):
            target = (RUNS_DIR / parsed.path.removeprefix("/runs/")).resolve()
            if not str(target).startswith(str(RUNS_DIR.resolve())) or not target.is_file():
                self.send_error(404)
                return
            run_name = target.parent.name
            download_name = f"{run_name}_{target.name}"
            self.send_response(200)
            self.send_header("Content-Type", "application/octet-stream")
            self.send_header("Content-Disposition", f'attachment; filename="{download_name}"')
            self.end_headers()
            self.wfile.write(target.read_bytes())
            return
        if parsed.path.startswith("/cleanup/"):
            target = (CLEANUP_DIR / parsed.path.removeprefix("/cleanup/")).resolve()
            if not str(target).startswith(str(CLEANUP_DIR.resolve())) or not target.is_file():
                self.send_error(404)
                return
            self.send_response(200)
            self.send_header("Content-Type", "application/octet-stream")
            self.send_header("Content-Disposition", f'attachment; filename="{target.name}"')
            self.end_headers()
            self.wfile.write(target.read_bytes())
            return
        if parsed.path == "/setup":
            self.send_response(200)
            self.send_header("Content-Type", "text/html; charset=utf-8")
            self.end_headers()
            self.wfile.write(render_setup_page())
            return
        if parsed.path == "/xml-updater":
            self.send_response(200)
            self.send_header("Content-Type", "text/html; charset=utf-8")
            self.end_headers()
            self.wfile.write(render_xml_editor_page())
            return
        if parsed.path == "/cash":
            params = parse_qs(parsed.query)
            query = params.get("q", [""])[0]
            try:
                page = int(params.get("page", ["1"])[0])
            except (TypeError, ValueError):
                page = 1
            self.send_response(200)
            self.send_header("Content-Type", "text/html; charset=utf-8")
            self.end_headers()
            self.wfile.write(render_cash_page(query=query, page=page))
            return
        if parsed.path == "/bills":
            self.send_response(200)
            self.send_header("Content-Type", "text/html; charset=utf-8")
            self.end_headers()
            self.wfile.write(render_bill_page())
            return
        if parsed.path == "/bill_excel_template.csv":
            template = (
                "Date,Party Ledger,Entry Type,Voucher Type,Debit Ledger,Credit Ledger,"
                "Amount,CGST,SGST,IGST,Total Amount,Narration\n"
                "03-06-2026,Suspense,purchase,Purchase,Purchase Accounts,Suspense,"
                "10000,900,900,0,11800,Manual bill example\n"
            )
            self.send_response(200)
            self.send_header("Content-Type", "text/csv; charset=utf-8")
            self.send_header("Content-Disposition", 'attachment; filename="manual_bill_template.csv"')
            self.end_headers()
            self.wfile.write(template.encode("utf-8"))
            return
        if parsed.path == "/cash_template.csv":
            template = (
                "Date,Cash Amount,Party Name,Type,Narration\n"
                "03-06-2026,2500,ABC Traders,Payment,Cash paid to ABC Traders\n"
                "04-06-2026,1800,XYZ Customer,Receipt,Cash received from XYZ Customer\n"
            )
            self.send_response(200)
            self.send_header("Content-Type", "text/csv; charset=utf-8")
            self.send_header("Content-Disposition", 'attachment; filename="cash_entries_template.csv"')
            self.end_headers()
            self.wfile.write(template.encode("utf-8"))
            return
        self.send_response(200)
        self.send_header("Content-Type", "text/html; charset=utf-8")
        self.end_headers()
        self.wfile.write(render_page())

    def do_POST(self) -> None:
        global BILL_LAST_RUN_DIR, CASH_LAST_RUN_DIR, CASH_RECEIPT_RUN_DIR, LAST_RUN_DIR
        if self.path == "/xml_upload":
            length = int(self.headers.get("Content-Length", "0"))
            files, _ = parse_multipart(self.rfile.read(length), self.headers.get("Content-Type", ""))
            try:
                if not files:
                    raise ValueError("Select an existing Tally XML file.")
                filename, data = files[0]
                count = load_xml_editor_file(filename, data)
                message = f"Opened {filename} with {count} voucher{'s' if count != 1 else ''}. You can update it repeatedly."
                page = render_xml_editor_page(message)
            except Exception as exc:
                page = render_xml_editor_page(str(exc), is_error=True)
            self.send_response(200)
            self.send_header("Content-Type", "text/html; charset=utf-8")
            self.end_headers()
            self.wfile.write(page)
            return
        if self.path == "/xml_update":
            length = int(self.headers.get("Content-Length", "0"))
            form = parse_qs(self.rfile.read(length).decode("utf-8", errors="ignore"), keep_blank_values=True)
            try:
                count = update_xml_editor_from_form(form)
                revision = int(XML_EDITOR_STATE.get("revision", 0))
                page = render_xml_editor_page(
                    f"Updated {count} voucher{'s' if count != 1 else ''}. Revision {revision} is ready to download; you can continue editing it here."
                )
            except Exception as exc:
                page = render_xml_editor_page(str(exc), is_error=True)
            self.send_response(200)
            self.send_header("Content-Type", "text/html; charset=utf-8")
            self.end_headers()
            self.wfile.write(page)
            return
        if self.path == "/setup":
            length = int(self.headers.get("Content-Length", "0"))
            form = parse_qs(self.rfile.read(length).decode("utf-8", errors="ignore"))
            run_dir = write_setup_outputs(form)
            self.send_response(200)
            self.send_header("Content-Type", "text/html; charset=utf-8")
            self.end_headers()
            self.wfile.write(render_setup_page("Created TallyPrime masters import files.", run_dir))
            return
        if self.path == "/delete":
            length = int(self.headers.get("Content-Length", "0"))
            form = parse_qs(self.rfile.read(length).decode("utf-8", errors="ignore"))
            file_id = form.get("file_id", [""])[0]
            deleted = ACTIVE_FILES.pop(file_id, None)
            run_dir = rebuild_active_outputs()
            message = "Deleted file from current batch." if deleted else "File was already removed."
            self.send_response(200)
            self.send_header("Content-Type", "text/html; charset=utf-8")
            self.end_headers()
            self.wfile.write(render_page(message, run_dir))
            return
        if self.path == "/clear":
            ACTIVE_FILES.clear()
            rebuild_active_outputs()
            self.send_response(200)
            self.send_header("Content-Type", "text/html; charset=utf-8")
            self.end_headers()
            self.wfile.write(render_page("Cleared current batch. Upload a fresh file now."))
            return
        if self.path == "/cash_delete":
            length = int(self.headers.get("Content-Length", "0"))
            form = parse_qs(self.rfile.read(length).decode("utf-8", errors="ignore"))
            file_id = form.get("file_id", [""])[0]
            deleted = CASH_FILES.pop(file_id, None)
            CASH_RECEIPT_RUN_DIR = None
            run_dir = rebuild_cash_outputs()
            message = "Deleted cash file from current batch." if deleted else "Cash file was already removed."
            self.send_response(200)
            self.send_header("Content-Type", "text/html; charset=utf-8")
            self.end_headers()
            self.wfile.write(render_cash_page(message, run_dir))
            return
        if self.path == "/cash_clear":
            CASH_FILES.clear()
            CASH_RECEIPT_RUN_DIR = None
            rebuild_cash_outputs()
            self.send_response(200)
            self.send_header("Content-Type", "text/html; charset=utf-8")
            self.end_headers()
            self.wfile.write(render_cash_page("Cleared cash batch. Upload a fresh Excel file now."))
            return
        if self.path == "/cash_apply_date":
            length = int(self.headers.get("Content-Length", "0"))
            form = parse_qs(self.rfile.read(length).decode("utf-8", errors="ignore"), keep_blank_values=True)
            submitted_date = form.get("undated_receipts_date", [""])[0]
            applied_date = normalize_date(submitted_date)
            if not applied_date:
                self.send_response(200)
                self.send_header("Content-Type", "text/html; charset=utf-8")
                self.end_headers()
                self.wfile.write(render_cash_page("Choose a valid date for the undated receipts.", is_error=True))
                return
            updated_entries: list[Entry] = []
            for item in CASH_FILES.values():
                for entry in item["entries"]:
                    if not normalize_date(entry.date):
                        entry.date = applied_date
                        entry.needs_review = "No"
                        entry.confidence = "High"
                        updated_entries.append(entry)
            run_dir = rebuild_cash_outputs()
            if updated_entries:
                CASH_RECEIPT_RUN_DIR = write_outputs(updated_entries, [{
                    "kind": "newly_dated_cash_receipts",
                    "rows": len(updated_entries),
                    "source_rows": len(updated_entries),
                    "source_total": round(sum(entry.amount for entry in updated_entries), 2),
                }])
            total_count = len(active_cash_entries())
            self.send_response(200)
            self.send_header("Content-Type", "text/html; charset=utf-8")
            self.end_headers()
            self.wfile.write(render_cash_page(
                f"Applied the date to {len(updated_entries)} receipts. XML now contains all {total_count} cash entries.",
                run_dir,
            ))
            return
        if self.path == "/cash_update":
            length = int(self.headers.get("Content-Length", "0"))
            form = parse_qs(self.rfile.read(length).decode("utf-8", errors="ignore"), keep_blank_values=True)
            updated_count = 0
            for file_id, item in CASH_FILES.items():
                for index, entry in enumerate(item["entries"]):
                    prefix = f"cash:{file_id}:{index}:"
                    updated = update_statement_entry_from_form(entry, form, prefix)
                    if updated.voucher_type == "Receipt":
                        updated.debit_ledger = "Cash"
                        updated.credit_ledger = updated.party_ledger
                    else:
                        updated.voucher_type = "Payment"
                        updated.debit_ledger = updated.party_ledger
                        updated.credit_ledger = "Cash"
                    item["entries"][index] = updated
                    updated_count += 1
            run_dir = rebuild_cash_outputs()
            pending_dates = sum(not normalize_date(entry.date) for entry in active_cash_entries())
            exported_count = len(active_cash_entries()) - pending_dates
            pending_note = f" {pending_dates} entries still need a date and are not yet in XML." if pending_dates else ""
            self.send_response(200)
            self.send_header("Content-Type", "text/html; charset=utf-8")
            self.end_headers()
            self.wfile.write(render_cash_page(
                f"Updated {updated_count} cash entries. XML now contains {exported_count} entries.{pending_note}",
                run_dir,
            ))
            return
        if self.path == "/cash_upload":
            length = int(self.headers.get("Content-Length", "0"))
            files, fields = parse_multipart(self.rfile.read(length), self.headers.get("Content-Type", ""))
            set_date_parse_mode("auto")
            CASH_RECEIPT_RUN_DIR = None
            default_cash_type = fields.get("default_cash_type", "auto")
            errors: list[str] = []
            from_date = normalize_date(fields.get("from_date", ""))
            to_date = normalize_date(fields.get("to_date", ""))
            if from_date and to_date and from_date > to_date:
                self.send_response(200)
                self.send_header("Content-Type", "text/html; charset=utf-8")
                self.end_headers()
                self.wfile.write(render_cash_page(
                    "From date cannot be later than To date. No file was processed.",
                    is_error=True,
                ))
                return
            rows_before_filter = 0
            rows_excluded = 0
            undated_excluded = 0
            for filename, data in files:
                save_path = UPLOADS_DIR / f"{datetime.now().strftime('%Y%m%d_%H%M%S')}_{filename}"
                save_path.write_bytes(data)
                try:
                    entries, raw = extract_cash_spreadsheet(save_path)
                    if default_cash_type in {"Payment", "Receipt"}:
                        for entry in entries:
                            entry.voucher_type = default_cash_type
                            entry.debit_ledger = "Cash" if default_cash_type == "Receipt" else entry.party_ledger
                            entry.credit_ledger = entry.party_ledger if default_cash_type == "Receipt" else "Cash"
                        raw["default_cash_type"] = default_cash_type
                    original_count = len(entries)
                    rows_before_filter += original_count
                    if from_date or to_date:
                        entries, file_excluded, file_undated_excluded = filter_cash_entries_by_date(
                            entries,
                            from_date,
                            to_date,
                        )
                        rows_excluded += file_excluded
                        undated_excluded += file_undated_excluded
                        raw["rows_before_date_filter"] = original_count
                        raw["rows"] = len(entries)
                        raw["source_rows"] = len(entries)
                        raw["source_total"] = round(sum(entry.amount for entry in entries), 2)
                        raw["date_filter"] = {
                            "from": from_date,
                            "to": to_date,
                            "excluded_rows": file_excluded,
                            "excluded_undated_rows": file_undated_excluded,
                        }
                    file_id = uuid.uuid4().hex
                    CASH_FILES[file_id] = {"filename": filename, "entries": entries, "raw_extracts": [raw]}
                except Exception as exc:
                    errors.append(f"{filename}: {exc}")
            run_dir = rebuild_cash_outputs()
            cash_entries = active_cash_entries()
            total_entries = len(cash_entries)
            payment_count = sum(entry.voucher_type == "Payment" for entry in cash_entries)
            receipt_count = sum(entry.voucher_type == "Receipt" for entry in cash_entries)
            pending_dates = sum(not normalize_date(entry.date) for entry in cash_entries)
            exported_count = total_entries - pending_dates
            if errors:
                message = " | ".join(errors)
            else:
                message = (
                    f"Extracted {total_entries} entries: {payment_count} payments and {receipt_count} receipts. "
                    f"XML contains {exported_count} dated entries."
                )
                if from_date or to_date:
                    range_from = human_date(from_date) if from_date else "the earliest date"
                    range_to = human_date(to_date) if to_date else "the latest date"
                    message += (
                        f" Applied date range {range_from} to {range_to} to every extracted row; "
                        f"{rows_excluded} of {rows_before_filter} rows were outside the range or undated."
                    )
                if pending_dates:
                    message += f" {pending_dates} receipts need a date before they can be added to XML."
            self.send_response(200)
            self.send_header("Content-Type", "text/html; charset=utf-8")
            self.end_headers()
            self.wfile.write(render_cash_page(message, run_dir, is_error=bool(errors)))
            return
        if self.path == "/bill_delete":
            length = int(self.headers.get("Content-Length", "0"))
            form = parse_qs(self.rfile.read(length).decode("utf-8", errors="ignore"))
            file_id = form.get("file_id", [""])[0]
            deleted = BILL_FILES.pop(file_id, None)
            run_dir = rebuild_bill_outputs()
            message = "Deleted bill file from current batch." if deleted else "Bill file was already removed."
            self.send_response(200)
            self.send_header("Content-Type", "text/html; charset=utf-8")
            self.end_headers()
            self.wfile.write(render_bill_page(message, run_dir))
            return
        if self.path == "/bill_clear":
            BILL_FILES.clear()
            rebuild_bill_outputs()
            self.send_response(200)
            self.send_header("Content-Type", "text/html; charset=utf-8")
            self.end_headers()
            self.wfile.write(render_bill_page("Cleared bill batch. Upload fresh bills now."))
            return
        if self.path == "/update_bills":
            length = int(self.headers.get("Content-Length", "0"))
            form = parse_qs(
                self.rfile.read(length).decode("utf-8", errors="ignore"),
                keep_blank_values=True,
            )
            updated = 0
            charge_ledgers = all_bill_charge_ledgers()
            for file_id, item in BILL_FILES.items():
                for index, entry in enumerate(item["entries"]):
                    prefix = f"bill:{file_id}:{index}:"
                    item["entries"][index] = update_bill_entry_from_form(
                        entry,
                        form,
                        prefix,
                        charge_ledgers,
                    )
                    updated += 1
            run_dir = rebuild_bill_outputs()
            message = f"Updated {updated} bill entr{'y' if updated == 1 else 'ies'} and regenerated the XML."
            self.send_response(200)
            self.send_header("Content-Type", "text/html; charset=utf-8")
            self.end_headers()
            self.wfile.write(render_bill_page(message, run_dir))
            return
        if self.path == "/bill_upload":
            length = int(self.headers.get("Content-Length", "0"))
            files, fields = parse_multipart(self.rfile.read(length), self.headers.get("Content-Type", ""))
            set_date_parse_mode(fields.get("date_format", "auto"))
            entry_type = fields.get("entry_type", "purchase").strip() or "purchase"
            note_type = fields.get("note_type", "regular").strip().lower() or "regular"
            if note_type in {"debit_note", "credit_note"}:
                entry_type = f"{entry_type}|{note_type}"
            for filename, data in files:
                save_path = UPLOADS_DIR / f"{datetime.now().strftime('%Y%m%d_%H%M%S')}_{filename}"
                save_path.write_bytes(data)
                try:
                    new_entries, raw = process_generated_bill_file(save_path, entry_type)
                    file_id = uuid.uuid4().hex
                    BILL_FILES[file_id] = {"filename": filename, "entries": new_entries, "raw_extracts": [raw]}
                except Exception as exc:
                    error_entry = Entry(filename, "Error", "Journal", "", DEFAULT_SUSPENSE_LEDGER, DEFAULT_SUSPENSE_LEDGER, DEFAULT_SUSPENSE_LEDGER, 0, str(exc), "Low", "Yes")
                    file_id = uuid.uuid4().hex
                    BILL_FILES[file_id] = {"filename": filename, "entries": [error_entry], "raw_extracts": [{"file": filename, "error": str(exc)}]}
            run_dir = rebuild_bill_outputs()
            total_entries = len(active_bill_entries())
            message = f"Added {len(files)} bill file(s). Current bill batch has {total_entries} entr{'y' if total_entries == 1 else 'ies'}."
            self.send_response(200)
            self.send_header("Content-Type", "text/html; charset=utf-8")
            self.end_headers()
            self.wfile.write(render_bill_page(message, run_dir))
            return
        if self.path == "/update_entries":
            length = int(self.headers.get("Content-Length", "0"))
            form = parse_qs(
                self.rfile.read(length).decode("utf-8", errors="ignore"),
                keep_blank_values=True,
            )
            updated = 0
            for file_id, item in ACTIVE_FILES.items():
                for index, entry in enumerate(item["entries"]):
                    prefix = f"entry:{file_id}:{index}:"
                    item["entries"][index] = update_statement_entry_from_form(entry, form, prefix)
                    updated += 1
            run_dir = rebuild_active_outputs()
            message = f"Updated {updated} entr{'y' if updated == 1 else 'ies'} and regenerated the XML."
            self.send_response(200)
            self.send_header("Content-Type", "text/html; charset=utf-8")
            self.end_headers()
            self.wfile.write(render_page(message, run_dir))
            return
        if self.path != "/upload":
            self.send_error(404)
            return
        length = int(self.headers.get("Content-Length", "0"))
        files, fields = parse_multipart(self.rfile.read(length), self.headers.get("Content-Type", ""))
        if fields.get("append_batch") != "yes":
            ACTIVE_FILES.clear()
            LAST_RUN_DIR = None
        set_date_parse_mode(fields.get("date_format", "auto"))
        bank_ledger_override = fields.get("bank_ledger", "").strip()
        if not bank_ledger_override:
            self.send_response(200)
            self.send_header("Content-Type", "text/html; charset=utf-8")
            self.end_headers()
            self.wfile.write(render_page("Enter the exact Tally bank ledger name before processing."))
            return
        set_bank_ledger_name(bank_ledger_override)
        entries: list[Entry] = []
        raw_extracts: list[dict] = []
        for filename, data in files:
            save_path = UPLOADS_DIR / f"{datetime.now().strftime('%Y%m%d_%H%M%S')}_{filename}"
            save_path.write_bytes(data)
            try:
                new_entries, raw = process_file(save_path, bank_ledger_override, fields.get("pdf_password", "").strip())
                new_entries = filter_entries_by_date(new_entries, fields.get("date_from", ""), fields.get("date_to", ""))
                file_id = uuid.uuid4().hex
                ACTIVE_FILES[file_id] = {"filename": filename, "entries": new_entries, "raw_extracts": [raw]}
                entries.extend(new_entries)
                raw_extracts.append(raw)
            except Exception as exc:
                error_entry = Entry(filename, "Error", "Journal", "", DEFAULT_SUSPENSE_LEDGER, DEFAULT_SUSPENSE_LEDGER, DEFAULT_SUSPENSE_LEDGER, 0, str(exc), "Low", "Yes")
                file_id = uuid.uuid4().hex
                ACTIVE_FILES[file_id] = {"filename": filename, "entries": [error_entry], "raw_extracts": [{"file": filename, "error": str(exc)}]}
                entries.append(error_entry)
                raw_extracts.append({"file": filename, "error": str(exc)})
        run_dir = rebuild_active_outputs()
        total_entries = len(active_entries())
        message = f"Added {len(files)} file(s). Current batch has {total_entries} entr{'y' if total_entries == 1 else 'ies'}."
        self.send_response(200)
        self.send_header("Content-Type", "text/html; charset=utf-8")
        self.end_headers()
        self.wfile.write(render_page(message, run_dir))

    def log_message(self, fmt: str, *args: object) -> None:
        print(f"{self.address_string()} - {fmt % args}")


class SingleBotServer(ThreadingHTTPServer):
    allow_reuse_address = False

    def server_bind(self) -> None:
        if hasattr(socket, "SO_EXCLUSIVEADDRUSE"):
            self.socket.setsockopt(socket.SOL_SOCKET, socket.SO_EXCLUSIVEADDRUSE, 1)
        super().server_bind()


if __name__ == "__main__":
    stop_other_servers_on_port()
    server = SingleBotServer((HOST, PORT), Handler)
    print(f"TallyPrime Entry Prep Bot running at http://{HOST}:{PORT}")
    print("Press Ctrl+C to stop.")
    server.serve_forever()

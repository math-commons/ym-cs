#!/usr/bin/env python3
"""Check local inline links and Lean source line references in the research notes."""
from pathlib import Path
import re
import sys
from urllib.parse import unquote, urlsplit

ROOT = Path(__file__).resolve().parents[1]
LINK = re.compile(r"\[([^\]\n]+)\]\(([^()\s]+)\)")
LINE = re.compile(r"L(\d+)(?:-L(\d+))?")


def main():
    documents = sorted(ROOT.glob("*.md")) + sorted((ROOT / "docs").rglob("*.md"))
    issues = []
    count = 0
    for doc in documents:
        for num, line in enumerate(doc.read_text().splitlines(), 1):
            for _, href in LINK.findall(line):
                link = urlsplit(href)
                if link.scheme == "https":
                    continue
                path = (doc.parent / unquote(link.path)).resolve() if link.path else doc
                reason = None
                if link.scheme or link.netloc or not path.is_relative_to(ROOT):
                    reason = "outside repository"
                elif not path.exists() or any(p.startswith(".") for p in path.relative_to(ROOT).parts):
                    reason = "missing or hidden file"
                elif path.suffix == ".lean" and link.fragment:
                    span = LINE.fullmatch(link.fragment)
                    if not span or not (1 <= int(span[1]) <= int(span[2] or span[1])
                                        <= len(path.read_text().splitlines())):
                        reason = "invalid line reference"
                if reason:
                    issues.append(f"{doc.relative_to(ROOT)}:{num}: {href} ({reason})")
                count += 1
    if issues:
        sys.exit("\n".join(issues))
    print(f"PASS {len(documents)} documents, {count} local links")


if __name__ == "__main__":
    main()

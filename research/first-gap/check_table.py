"""Compare minimum-points.csv with Ayala's public d_histograms.txt.

Give a local path as the only argument. No downloads are made.
The separate graph exclusion at k=6911 is required for that last value.
"""
from pathlib import Path
import csv
import json
import re
import sys


def compare(histogram_text):
    directory = Path(__file__).resolve().parent
    orders = json.loads((directory / "orders.json").read_bytes())["orders"]
    available = {1: 0}
    n = 0
    for line in histogram_text.splitlines():
        line = line.strip()
        if line.startswith("#") or not line:
            continue
        header = re.fullmatch(r"d-histogram for n=(\d+):", line)
        if header:
            if int(header[1]) != n+1:
                raise ValueError("Histogram sizes out of sequence")
            n += 1
            continue
        item = re.fullmatch(r"d=(\d+):\s*(\d+)", line)
        if not item or not n or int(item[2]) <= 0:
            raise ValueError("Unexpected histogram row")
        available.setdefault(int(item[1]), n)
    if n != 15 or 6911 in available or 4967 in available:
        raise ValueError("Unexpected scope or contents")
    with (directory / "minimum-points.csv").open(encoding="utf-8", newline="") as f:
        entries = list(csv.DictReader(f))
    if len(entries) != 6911 or len(orders) != 6911:
        raise ValueError("Wrong number of entries")
    count = 0
    for k, (line, order) in enumerate(zip(entries, orders), 1):
        expected = available.get(k, 16 if k < 6911 else 17)
        if (int(line["open_sets"]) != k or int(line["minimum_points"]) != expected
                or len(order) < expected or (expected >= 16 and len(order) != expected)):
            raise ValueError(f"Disagreement at {k}")
        count += int(expected == 16)
    print(f"PASS. 6,911 entries compared, including {count:,} needing 16 points.")
    print("Use verify_orders.py and the two exclusion checks for the remaining evidence.")


if __name__ == "__main__":
    compare(Path(sys.argv[1]).read_text(encoding="utf-8-sig"))

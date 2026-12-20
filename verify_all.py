#!/usr/bin/env python3
"""Independently re-verify every (k, n, d) row in our exhaustive CSV files
using the direct-definition verifier verify_1093.py (no Kummer, no m | L_k)."""

from __future__ import annotations
import csv
import json
import sys
sys.path.append("/home/alvaro/Work/erdos-1093")
from verify_1093 import verify


def main(paths: list[str], out_csv: str, out_json: str):
    seen = set()
    rows = []
    for p in paths:
        with open(p) as f:
            for r in csv.DictReader(f):
                k = int(r["k"])
                n = int(r["n"])
                d = int(r["d"])
                if (k, n) in seen:
                    continue
                seen.add((k, n))
                v = verify(n, k, cross_check_comb=(n <= 10000))
                assert v["is_good"], f"FAILED goodness: k={k}, n={n}, block={v['blocking_prime']}"
                assert v["deficiency"] == d, f"FAILED deficiency: k={k}, n={n}, got={v['deficiency']} expected={d}"
                assert d >= 1, f"Unexpected d=0 row: k={k}, n={n}"
                rows.append({
                    "k": k,
                    "n": n,
                    "d": d,
                    "n_str": str(n),
                    "digits": len(str(n)),
                    "smooth_elements": [str(x) for x in v["smooth_elements"]],
                })

    rows.sort(key=lambda x: (x["k"], x["n"]))
    with open(out_csv, "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(["k", "n", "d", "digits", "smooth_elements"])
        for x in rows:
            w.writerow([x["k"], x["n_str"], x["d"], x["digits"], ";".join(x["smooth_elements"])])

    with open(out_json, "w") as f:
        json.dump(rows, f, indent=2)

    d1 = [x for x in rows if x["d"] == 1]
    d2 = [x for x in rows if x["d"] >= 2]
    print(f"INDEPENDENTLY VERIFIED {len(rows)} solutions: d=1: {len(d1)}, d>=2: {len(d2)}")
    if d1:
        print(f"  Max k with d=1: k={max(x['k'] for x in d1)}")
        print("  Top 10 largest k (d=1):")
        for x in sorted(d1, key=lambda r: (r["k"], r["n"]))[-10:]:
            print(f"    k={x['k']}, d=1, n={x['n_str']} ({x['digits']} digits), smooth={x['smooth_elements']}")
    if d2:
        print(f"  Max k with d>=2: k={max(x['k'] for x in d2)}")
        print("  ALL d>=2 solutions:")
        for x in d2:
            print(f"    k={x['k']:2d}, d={x['d']}, n={x['n_str']}, smooth={x['smooth_elements']}")


if __name__ == "__main__":
    main(
        sys.argv[1:],
        "/home/alvaro/Work/erdos-1093/results_exhaustive.csv",
        "/home/alvaro/Work/erdos-1093/results_exhaustive.json",
    )

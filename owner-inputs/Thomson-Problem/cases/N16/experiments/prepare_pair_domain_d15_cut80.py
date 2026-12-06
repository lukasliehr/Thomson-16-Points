"""Prepare a small D15 pair-cutoff SOS subspace at the certified 4/5 cap.

This wraps the existing numerical face projection with the stronger N16
pair-harmonic cutoff.  It only prepares zero-margin auxiliary blocks; no
solver or certificate claim is made here.
"""
import argparse
import hashlib
import json
import pickle
import sys
from fractions import Fraction as Q
from pathlib import Path

import prepare_pair_domain as base
import tp_core as TP


def cutoff_weights_80():
    r = TP.pscale(TP.ONE, Q(4, 5))
    gaps = [TP.padd(r, x, -1) for x in (TP.U, TP.V, TP.T)]
    return {
        "cutoff": (gaps[0], 1, "Z2"),
        "cutoff-det": (TP.pmul(gaps[0], TP.DET), 4, "Z2"),
        "cutoff-product": (
            TP.pmul(TP.pmul(gaps[0], gaps[1]), gaps[2]), 3, "S3"
        ),
        "cutoff-sum": (TP.padd(TP.padd(gaps[0], gaps[1]), gaps[2]), 1, "S3"),
    }


def main():
    # The base preparer is deliberately reused so its projection and metric
    # checks remain byte-for-byte the established workflow.  Only its
    # localized weight map is replaced.
    base.cutoff_weights = cutoff_weights_80
    base.main()
    # The inherited preparer records its historical 89/100 label.  Rewrite
    # that descriptive field in both saved objects so the artifact cannot be
    # mistaken for the older domain.
    output = Path(sys.argv[3])
    report_path = Path(str(output) + ".report.json")
    report = json.loads(report_path.read_text())
    report["domain_requirement"] = "Every pair dot <=4/5"
    report["cutoff"] = "4/5"
    report_path.write_text(json.dumps(report, indent=2) + "\n")
    with output.open("rb") as stream:
        payload = pickle.load(stream)
    payload["report"]["domain_requirement"] = "Every pair dot <=4/5"
    payload["report"]["cutoff"] = "4/5"
    with output.open("wb") as stream:
        pickle.dump(payload, stream)


if __name__ == "__main__":
    main()

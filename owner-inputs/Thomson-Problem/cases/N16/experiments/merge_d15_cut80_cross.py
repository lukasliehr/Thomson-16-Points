"""Merge selected 4/5-cutoff blocks and one cross-Gram field into D15.

The input is an existing full D15 face, a prepared zero-margin pair-cutoff
subspace, and the localized cross-Gram response JSON.  The cross-Gram
response is represented by one 1x1 PSD block because its repaired Gram
matrices have already been checked in the response screen.  This is a
numerical native-SDP proposal, not a certificate.
"""
import argparse
import hashlib
import json
import pickle
import time
from pathlib import Path

import numpy as np
import scipy.linalg as la

from native_result_io import load_result


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("base")
    ap.add_argument("pair_aux")
    ap.add_argument("cross_json")
    ap.add_argument("output")
    ap.add_argument("--pair-threshold", type=float, default=1e-6)
    args = ap.parse_args()
    start = time.time()

    base = load_result(args.base)
    with open(args.pair_aux, "rb") as f:
        pair = pickle.load(f)
    cross = json.loads(Path(args.cross_json).read_text())
    assert base["report"]["N"] == pair["N"] == cross["N"] == 16
    assert base["report"]["D"] == pair["D"] == cross["D"] == 15
    assert all(b.get("margin_weight", 0.0) == 0.0 for b in pair["blocks"])
    assert len(base["b"]) == 1041

    # The preparer already selected negative directions.  Keep the first
    # (largest-response) directions down to the requested threshold; this
    # produces a small 12-coordinate pair augmentation in the current run.
    keep_blocks = []
    keep_mats = []
    for block, mat in zip(pair["blocks"], pair["mats"]):
        vals = block.get("dual_eigenvalues", [])
        if not vals or min(vals) >= -args.pair_threshold:
            continue
        keep_blocks.append(block)
        keep_mats.append(mat)
    assert keep_mats, "pair response selected no negative blocks"
    assert all(m[0].shape[0] == len(base["b"]) for m in keep_mats)

    # Use the strongest all-field cross-Gram response.  The response script
    # checks its repaired PSD matrices and candidate/derivative dependencies;
    # the merged map only needs its resulting coefficient column.
    results = cross["results"]
    record = max(results, key=lambda r: float(r["repaired_pairing"]))
    # Pairings are negative, so choose the most negative record explicitly.
    record = min(results, key=lambda r: float(r["repaired_pairing"]))
    column = np.asarray([float(x) for x in record["column"]], dtype=float)
    assert column.shape == (len(base["b"]),)
    cross_mat = (column[:, None], 1,
                 (np.array([0]), np.array([0])), np.ones(1), np.eye(1))

    mats = list(base["mats"]) + keep_mats + [cross_mat]
    A = np.hstack([m[0] for m in mats])
    row_scale = np.maximum(la.norm(A, axis=1), 1e-100)
    U, singular, _ = la.svd(A / row_scale[:, None], full_matrices=False)
    rank = len(base["b"]) - 3
    target = np.asarray(base["b"], dtype=float) / row_scale
    residual = float(la.norm(target - U[:, :rank] @ (U[:, :rank].T @ target)))
    assert rank == 1038 and singular[rank - 1] > 100 * singular[rank]
    assert residual < 1e-8

    cross_meta = {
        "name": "cross-gram-localized-all-fields-cut80",
        "order": 1,
        "face": 1,
        "margin_weight": 0.0,
        "field_indices": record["active_field_indices"],
        "repaired_pairing": record["repaired_pairing"],
        "antiprism_aggregate": record["antiprism_aggregate"],
        "candidate_value_gradient_residuals": record[
            "candidate_value_gradient_residuals"
        ],
        "source_response_record": "all-fields (minimum repaired pairing)",
    }
    blocks = list(base["report"]["blocks"]) + keep_blocks + [cross_meta]
    report = dict(
        base["report"],
        blocks=blocks,
        rank=rank,
        expected_rank=rank,
        singular_tail=singular[-12:].tolist(),
        range_residual=residual,
        gram_coordinates=sum(len(m[3]) for m in mats),
        base_input_unchanged=True,
        pair_cutoff="4/5",
        pair_blocks_selected=[b["name"] for b in keep_blocks],
        pair_threshold=args.pair_threshold,
        cross_gram_field=cross_meta,
        elapsed_seconds=time.time() - start,
        global_optimality_proved=False,
        merge_source_sha256={
            str(Path(args.base)): sha(args.base),
            str(Path(args.pair_aux)): sha(args.pair_aux),
            str(Path(args.cross_json)): sha(args.cross_json),
            str(Path(__file__)): sha(__file__),
        },
    )
    proposal = dict(base, mats=mats, report=report)
    with open(args.output, "wb") as f:
        pickle.dump(proposal, f)
    Path(args.output + ".report.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({
        "rank": rank,
        "singular_tail": singular[-12:].tolist(),
        "range_residual": residual,
        "gram_coordinates": report["gram_coordinates"],
        "pair_blocks_selected": report["pair_blocks_selected"],
        "cross_pairing": record["repaired_pairing"],
        "elapsed_seconds": report["elapsed_seconds"],
    }, indent=2), flush=True)


if __name__ == "__main__":
    main()

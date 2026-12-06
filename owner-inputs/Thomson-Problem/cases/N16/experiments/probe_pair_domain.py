"""Numerical N16 dual screen on the certified pair-dot domain t < 89/100.

Only the conditioning metric is sampled. Candidate vanishing is imposed by
the existing numerical face projection. This file does not prove positivity
or infeasibility and does not launch an SDP.
"""
import copy
from fractions import Fraction as Q
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / 'numerics'))
import probe_localizers as probe
import tp_core as TP


def cutoff_weights():
    r = TP.pscale(TP.ONE, Q(89, 100))
    gaps = [TP.padd(r, x, -1) for x in (TP.U, TP.V, TP.T)]
    return {
        'cutoff': (gaps[0], 1, 'Z2'),
        'cutoff-det': (TP.pmul(gaps[0], TP.DET), 4, 'Z2'),
        'cutoff-product': (TP.pmul(TP.pmul(gaps[0], gaps[1]), gaps[2]), 3, 'S3'),
        'cutoff-sum': (TP.padd(TP.padd(gaps[0], gaps[1]), gaps[2]), 1, 'S3'),
    }


def main():
    original_weights = probe.extra_weights
    probe.extra_weights = lambda: dict(original_weights(), **cutoff_weights())
    original_metric = probe.P2.sample_gram

    def unweighted_metric(mod, block, **kwargs):
        sampled = copy.copy(block)
        sampled.weight = '1'
        return original_metric(mod, sampled, **kwargs)

    probe.P2.sample_gram = unweighted_metric
    probe.main()
    output = Path(sys.argv[3])
    report = json.loads(output.read_text())
    report['domain_requirement'] = 'Gram-positive triples with every coordinate <=89/100'
    report['localization_source'] = 'cases/N16/experiments/pair_localization.py'
    report['normalization'] = 'Unweighted sampled polynomial-square metric'
    paths = [Path(__file__), Path(probe.__file__), ROOT / 'numerics/tp_core.py',
             ROOT / 'numerics/pipeline2.py', ROOT / 'cases/N16/experiments/tetra_model.py',
             ROOT / 'cases/N16/experiments/pair_localization.py',
             Path(sys.argv[1]), Path(sys.argv[2])]
    report['source_sha256'] = {str(p.relative_to(ROOT) if p.is_absolute() else p):
                             hashlib.sha256(p.read_bytes()).hexdigest() for p in paths}
    output.write_text(json.dumps(report, indent=2) + '\n')


if __name__ == '__main__':
    main()

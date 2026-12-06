"""Bounded N16 scalar-stationary response screen at the exact 19/25 cap.

This replays the established tuned-field and localized cross-Gram diagnostics
with only their Hermite upper endpoint changed from 89/100 to 19/25.  It is a
numerical response screen, not a certificate or an SDP solve.  Run on GCP.
"""
import argparse
from fractions import Fraction as Q
import hashlib
import json
import os
from pathlib import Path
import resource
import subprocess
import sys
import tempfile
import time


ROOT = Path(__file__).resolve().parents[3]
TUNED = ROOT / 'cases/N16/experiments/tuned_degree6_field.py'
LOCALIZED = ROOT / 'cases/N16/experiments/cross_gram_localized.py'
EXPECTED_FUNCTIONAL_SHA256 = (
    '95e0c60e4ba9d84e2e080b433e281583e11c828d9cc93d5da8b0192ed898bcad')
EXPECTED_BASE_SHA256 = {
    TUNED: 'a876ea084643d95ba8d9607db6964b41bf8ca4d1629adbe67884b225d47dd3a2',
    LOCALIZED: 'fd77ede8bf6a285bf246eef238444ba4d418c1c1399757acf4d55950d1f03fa2',
}
CAP = Q(19, 25)
GATE = Q(-1, 5_000_000)  # -2e-7


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def derived_path(summary, label, suffix):
    return summary.with_name(summary.stem + f'.{label}.{suffix}')


def variant_source(path):
    """Make the two audited endpoint substitutions and nothing else."""
    source = path.read_text()
    replacements = (
        ('cap=mp.mpf(89)/100', 'cap=mp.mpf(19)/25'),
        ("'threshold':'89/100'", "'threshold':'19/25'"),
    )
    for old, new in replacements:
        if source.count(old) != 1:
            raise RuntimeError(f'Expected one occurrence of {old!r} in {path}')
        source = source.replace(old, new)
    return source, replacements


def run_variant(base, functional, output, log, timeout_seconds):
    source, replacements = variant_source(base)
    with tempfile.TemporaryDirectory(prefix='n16-cap76-screen-') as directory:
        variant = Path(directory) / base.name
        variant.write_text(source)
        with log.open('w') as stream:
            subprocess.run(
                [sys.executable, str(variant), str(functional), str(output)],
                cwd=ROOT, check=True, stdout=stream, stderr=subprocess.STDOUT,
                timeout=max(1., timeout_seconds),
                env={**os.environ,
                     'OMP_NUM_THREADS': '1', 'OPENBLAS_NUM_THREADS': '1',
                     'MKL_NUM_THREADS': '1',
                     'PYTHONPATH': os.pathsep.join(
                         [str(ROOT / 'numerics'),
                          str(ROOT / 'cases/N16/experiments'),
                          os.environ.get('PYTHONPATH', '')])})
        report = json.loads(output.read_text())
        temporary_digest = sha(variant)
        temporary_key = str(variant)
        assert report['source_sha256'].pop(temporary_key) == temporary_digest
    report['cap76_variant'] = {
        'base_source': str(base.relative_to(ROOT)),
        'base_source_sha256': sha(base),
        'transformed_source_sha256': temporary_digest,
        'exact_substitutions': [[old, new] for old, new in replacements],
        'all_other_source_bytes_unchanged': True,
    }
    return report


def positive_string(value):
    return Q(value) > 0


def validate_tuned(report):
    assert (report['N'], report['D'], report['threshold']) == (16, 15, '19/25')
    assert len(report['results']) == 2
    assert {row['sign'] for row in report['results']} == {1, -1}
    maximum_dependency = Q(0)
    for row in report['results']:
        dependencies = [abs(Q(x)) for x in row['candidate_value_gradient_residuals']]
        maximum_dependency = max([maximum_dependency] + dependencies)
        assert maximum_dependency < Q(1, 10**90)
        assert positive_string(row['antiprism_aggregate'])
        assert all(positive_string(control['off_gap']) and
                   positive_string(control['anchor_gap'])
                   for control in row['pointwise_controls'])
    return maximum_dependency


def validate_localized(report):
    assert (report['N'], report['D'], report['threshold']) == (16, 15, '19/25')
    assert len(report['results']) == 4
    assert {tuple(row['active_field_indices']) for row in report['results']} == {
        (0, 1), (0, 1, 2), (0, 1, 3), (0, 1, 2, 3)}
    maximum_dependency = Q(0)
    maximum_identity = Q(0)
    for row in report['results']:
        assert row['status'] in ('Solved', 'AlmostSolved')
        dependencies = [abs(Q(x)) for x in row['candidate_value_gradient_residuals']]
        identities = [abs(Q(repair['post_repair_identity_error']))
                      for repair in row['repairs']]
        maximum_dependency = max([maximum_dependency] + dependencies)
        maximum_identity = max([maximum_identity] + identities)
        assert maximum_dependency < Q(1, 10**90)
        assert maximum_identity < Q(1, 10**90)
        assert positive_string(row['antiprism_aggregate'])
        assert all(positive_string(control['off_gap']) and
                   positive_string(control['anchor_gap'])
                   for control in row['pointwise_controls'])
    # The underlying diagnostic asserts strict positive definiteness for all
    # repaired Gram matrices before it writes a result.
    return maximum_dependency, maximum_identity


def enrich(report, functional, cap_report, wrapper_hash):
    report['scope'] = ('Stable stationary N16 configurations in the stated '
                       'energy sublevel; includes global minimizers')
    report['all_sublevel_configurations_claim'] = False
    report['canonical_cap_report'] = str(cap_report)
    report['canonical_cap_report_sha256'] = sha(cap_report)
    report['final_functional'] = str(functional)
    report['final_functional_sha256'] = sha(functional)
    report['functional_coordinate_basis'] = 'symmetric monomial coefficients'
    report['source_sha256'][str(Path(__file__).relative_to(ROOT))] = wrapper_hash
    report['source_sha256'][str(cap_report)] = sha(cap_report)
    report['source_sha256'][str(functional)] = sha(functional)
    report['global_optimality_proved'] = False
    report['numerical_diagnostic_only'] = True


def main():
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    if sys.platform != 'linux' or ROOT.name != 'General_N_20260920':
        raise RuntimeError('Run numerical screening on GCP only')
    resource.setrlimit(resource.RLIMIT_AS, (2*1024**3, 2*1024**3))
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('functional')
    parser.add_argument('cap_report')
    parser.add_argument('output')
    parser.add_argument('--seconds', type=float, default=45.)
    args = parser.parse_args()
    assert 1 <= args.seconds <= 45
    started = time.monotonic()
    functional = Path(args.functional)
    cap_report = Path(args.cap_report)
    summary_path = Path(args.output)
    assert sha(functional) == EXPECTED_FUNCTIONAL_SHA256
    assert all(sha(path) == digest for path, digest in EXPECTED_BASE_SHA256.items())
    functional_data = json.loads(functional.read_text())
    assert functional_data['N'] == 16 and functional_data['D'] == 15
    assert functional_data['coordinate_basis'] == 'symmetric monomial coefficients'
    assert len(functional_data['functional']) == 1041
    assert not functional_data['global_optimality_proved']
    cap_data = json.loads(cap_report.read_text())
    assert cap_data['N'] == 16 and cap_data['D'] == 8
    assert cap_data['pair_stability_localization_checks_passed']
    assert cap_data['prerequisites_verified'] and cap_data['derivative_envelopes_verified']
    assert cap_data['rational_linear_solves_checked']
    assert Q(cap_data['strict_pair_dot_upper_bound']) == CAP
    assert cap_data['all_sublevel_configurations_claim'] is False
    assert cap_data['global_optimality_proved'] is False
    assert cap_data['scope'].startswith('Stable stationary N16')

    tuned_path = derived_path(summary_path, 'tuned', 'json')
    tuned_log = derived_path(summary_path, 'tuned', 'log')
    localized_path = derived_path(summary_path, 'localized', 'json')
    localized_log = derived_path(summary_path, 'localized', 'log')
    remaining = args.seconds - (time.monotonic()-started)
    tuned = run_variant(TUNED, functional, tuned_path, tuned_log, min(24., remaining))
    tuned_dependency = validate_tuned(tuned)
    remaining = args.seconds - (time.monotonic()-started)
    if remaining <= 1:
        raise TimeoutError('No time remains for the localized screen')
    localized = run_variant(
        LOCALIZED, functional, localized_path, localized_log, remaining)
    localized_dependency, localized_identity = validate_localized(localized)
    wrapper_hash = sha(__file__)
    enrich(tuned, functional, cap_report, wrapper_hash)
    enrich(localized, functional, cap_report, wrapper_hash)
    tuned['validation'] = {
        'candidate_value_gradient_residual_bound': '1e-90',
        'maximum_candidate_value_gradient_residual': str(tuned_dependency),
        'positive_antiprism_aggregates_checked': True,
        'positive_pointwise_controls_checked': True,
    }
    localized['validation'] = {
        'repaired_psd_checks_passed_in_source_diagnostic': True,
        'identity_and_dependency_bound': '1e-90',
        'maximum_candidate_value_gradient_residual': str(localized_dependency),
        'maximum_post_repair_identity_error': str(localized_identity),
        'positive_antiprism_aggregates_checked': True,
        'positive_pointwise_controls_checked': True,
    }
    tuned_path.write_text(json.dumps(tuned, indent=2)+'\n')
    localized_path.write_text(json.dumps(localized, indent=2)+'\n')
    best_tuned = min(Q(row['dual_pairing']) for row in tuned['results'])
    best_localized = min(Q(row['repaired_pairing'])
                         for row in localized['results'])
    gate_met = best_localized <= GATE
    summary = {
        'N': 16, 'D': 15, 'cap': str(CAP),
        'scope': ('Stable stationary N16 configurations in the stated energy '
                  'sublevel; includes global minimizers'),
        'all_sublevel_configurations_claim': False,
        'final_functional': str(functional),
        'final_functional_sha256': sha(functional),
        'functional_coordinate_basis': functional_data['coordinate_basis'],
        'functional_coordinate_count': len(functional_data['functional']),
        'saved_margin': '-2.0916866959960027e-6',
        'canonical_cap_report': str(cap_report),
        'canonical_cap_report_sha256': sha(cap_report),
        'tuned_report': str(tuned_path),
        'tuned_report_sha256': sha(tuned_path),
        'localized_report': str(localized_path),
        'localized_report_sha256': sha(localized_path),
        'best_tuned_dual_pairing': str(best_tuned),
        'best_localized_repaired_normalized_pairing': str(best_localized),
        'further_pair_localizer_gate': str(GATE),
        'further_pair_localizer_screen_authorized': gate_met,
        'repaired_psd_identity_and_stationary_controls_checked': True,
        'elapsed_seconds': time.monotonic()-started,
        'peak_rss_kib': resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
        'one_thread_requested': True,
        'address_space_limit_bytes': 2*1024**3,
        'numerical_diagnostic_only': True,
        'global_optimality_proved': False,
        'source_sha256': {
            str(Path(__file__).relative_to(ROOT)): wrapper_hash,
            str(TUNED.relative_to(ROOT)): sha(TUNED),
            str(LOCALIZED.relative_to(ROOT)): sha(LOCALIZED),
            str(functional): sha(functional),
            str(cap_report): sha(cap_report),
        },
    }
    summary_path.write_text(json.dumps(summary, indent=2)+'\n')
    print(json.dumps(summary, indent=2), flush=True)


if __name__ == '__main__':
    main()

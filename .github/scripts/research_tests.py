"""Run the research tests, as CI does, against the pinned checkout of Adynatos.

Run it under the Lake environment of an Adynatos checkout, after laying this
repository's files over that checkout, and pass the checkout:

    cd adynatos
    lake env python3 -BS ../.github/scripts/research_tests.py . --shard 0 --shards 4

The tests are the 11 research modules in this repository, and 24 methods of
Adynatos's own tests that checked this research until it moved here. Each
test goes to the shard with the least work so far, slowest first, using the
seconds one run took. Any skip fails the run, since it means the toolchain is
incomplete.
"""
import argparse
import os
from pathlib import Path
import sys
import unittest

# Seconds per test in one run at 64bae31, four tests at a time.
SECONDS = {
    'test_tower_bounds': 1649,
    'test_order_units': 786,
    'test_prime_transfer': 758,
    'test_local_norm': 636,
    'test_class_coverage': 486,
    'test_norm_shadow': 213,
    'test_near_square.SquareProofs.test_unbounded': 166,
    'test_exhaustive.CaseProofs.test_proper_cover': 160,
    'test_affine_image.IntegralImage.test_export': 138,
    'test_affine_image.IntegralImage.test_same_residues_wrong_side': 98,
    'test_local_patch': 92,
    'test_periodic_separation': 85,
    'test_forced.FactorProofs.test_unbounded': 70,
    'test_forced.FactorProofs.test_interval': 67,
    'test_family_cover.FamilyProofs.test_escape': 44,
    'test_heights': 38,
    'test_affine_image.IntegralImage.test_unrelated_maps': 28,
    'test_quadratic_gap.QuadraticProofs.test_kernel_rejects_weakened_condition': 18,
    'test_exact_partition.PartitionTests.test_seven_and_witness': 10,
    'test_theorems.CatalogueTests.test_inventory': 10,
    'test_near_square.SquareSearch.test_progressions': 9,
    'test_paired_forms.PairDiscovery.test_predictors_on_units': 8,
    'test_norm_characters': 7,
    'test_quadratic_gap.QuadraticTests.test_conditional_rules': 7,
    'test_theorems.CatalogueTests.test_cases': 7,
    'test_exact_partition.PartitionTests.test_incomplete': 6,
    'test_exhaustive.CaseSearch.test_primitive_split': 5,
    'test_root_obstruction.ObstructionTests.test_arbitrary_quotients': 5,
    'test_root_spacing.SpacingTests.test_both_orders_and_orientations': 5,
    'test_theorems.CatalogueTests.test_controls': 5,
    'test_theorems.CatalogueTests.test_one_round': 5,
    'test_local_filtration': 4,
    'test_additive.AdditiveTests.test_fixed_totals': 2,
    'test_additive.AdditiveTests.test_saved_modular_samples': 2,
    'test_affine_image.IntegralImage.test_separate': 2,
}


def shards(count):
    loads = [[0, []] for _ in range(count)]
    for test in sorted(SECONDS, key=lambda t: (-SECONDS[t], t)):
        lightest = min(loads, key=lambda load: load[0])
        lightest[0] += SECONDS[test]
        lightest[1].append(test)
    return [tests for _, tests in loads]


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument('adynatos', type=Path, help='the Adynatos checkout, with this repository laid over it')
    parser.add_argument('--shard', type=int, default=0, help='zero-based shard index')
    parser.add_argument('--shards', type=int, default=1, help='number of shards')
    args = parser.parse_args()
    if not 0 <= args.shard < args.shards:
        parser.error('expected 0 <= --shard < --shards')
    os.chdir(args.adynatos)
    sys.path.insert(0, str(args.adynatos.resolve()))
    tests = shards(args.shards)[args.shard]
    print('\n'.join(tests), flush=True)
    suite = unittest.defaultTestLoader.loadTestsFromNames(tests)
    result = unittest.TextTestRunner(verbosity=2).run(suite)
    if result.skipped:
        sys.exit(f'{len(result.skipped)} tests skipped')
    sys.exit(not result.wasSuccessful())


if __name__ == '__main__':
    main()

import random
import unittest
from itertools import islice, product

from schur_lab.core import (
    B, G, R, appendix_coloring, count_colorings, count_type4_by_subsets,
    count_with_symmetry, enumerate_green_solutions, enumerate_type4,
    enumerate_type5, extension_sums, extremal_count, extremal_family,
    extremal_length, free_positions_ordinary, green_solution_stats,
    has_few_singleton_green_solution, is_admissible, is_sum_free_mask,
    class_mask, is_valid, lemma71_coloring, mod11_coloring, mod5_coloring,
    mod5_conditions, optimal_triple, ordinary_coloring,
    partitions_at_most, passes_test, reflection_count,
    restricted_partitions, support_clause_counts, threshold, type4_conditions,
    type4_domains, type_counts, violations, word_of,
)


class TestFormulas(unittest.TestCase):
    def test_threshold_known_values(self):
        # Ahmed-Schaal values for k = 3, 4, 5, 6 quoted in the paper.
        self.assertEqual([threshold(k) for k in (3, 4, 5, 6)],
                         [23, 32, 41, 49])
        self.assertEqual(threshold(11), 94)  # counterexample to 9v-13
        self.assertEqual(threshold(2), 14)

    def test_extremal_count_table12(self):
        expected = {6: (648, 198, 846), 11: (157464, 0, 157464),
                    16: (38263752, 458780, 38722532),
                    21: (9298091736, 0, 9298091736),
                    26: (2259436291848, 738197624, 2260174489472)}
        for k, (t5, t4, total) in expected.items():
            counts = type_counts(k)
            self.assertEqual((counts["type5"], counts["type4"]), (t5, t4))
            self.assertEqual(extremal_count(k), total)

    def test_reflection_formula_k6(self):
        self.assertEqual(reflection_count(6), 26)


class TestValidity(unittest.TestCase):
    def test_repeated_summands_count(self):
        # Green {4, 8, 12}: 4 + 4 + 4 = 12 is a green solution.
        col = tuple(G if v in (4, 8, 12) else R if v % 2 else B
                    for v in range(1, 13))
        self.assertFalse(is_valid(col, 3))
        self.assertEqual(violations(col, 3)["green_targets"], [12])

    def test_sum_free_repetition(self):
        self.assertFalse(is_sum_free_mask((1 << 3) | (1 << 6)))
        self.assertTrue(is_sum_free_mask((1 << 3) | (1 << 5)))

    def test_word_roundtrip(self):
        col = ordinary_coloring(5)
        self.assertEqual(len(col), extremal_length(5))
        self.assertTrue(is_valid(col, 5))


class TestEnumeration(unittest.TestCase):
    def test_full_counts_up_to_6(self):
        for k in range(2, 7):
            cnt, _ = count_with_symmetry(k, extremal_length(k), "full")
            self.assertEqual(cnt, extremal_count(k), k)

    def test_restricted_counts_up_to_6(self):
        # Theorem 1.3: the two tests j in {1, 3} preserve extremals.
        for k in range(2, 7):
            cnt, _ = count_with_symmetry(k, extremal_length(k), "restricted")
            self.assertEqual(cnt, extremal_count(k), k)

    def test_no_coloring_at_threshold(self):
        for k in range(2, 7):
            for mode in ("full", "restricted"):
                cnt, _ = count_with_symmetry(k, threshold(k), mode)
                self.assertEqual(cnt, 0, (k, mode))

    def test_collected_colorings_match_family(self):
        cols, _ = count_colorings(4, extremal_length(4), "full",
                                  collect=True)
        self.assertEqual(set(cols), set(extremal_family(4)))

    def test_single_test_counts(self):
        # (k-2, 1, 1) alone preserves extremals for k <= 5, not k = 6.
        for k, expected in ((3, 18), (4, 54), (5, 162), (6, 1250)):
            lam = tuple(sorted((k - 2, 1, 1), reverse=True))
            cnt, _ = count_with_symmetry(k, extremal_length(k), (lam,))
            self.assertEqual(cnt, expected, k)

    def test_below_extremal_counts(self):
        for k, expected in ((2, 114), (3, 42), (4, 174), (5, 162)):
            cnt, _ = count_with_symmetry(k, threshold(k) - 2, "full")
            self.assertEqual(cnt, expected, k)


class TestConstructions(unittest.TestCase):
    def test_family_valid_and_complete_up_to_7(self):
        for k in range(2, 8):
            fam = list(extremal_family(k))
            self.assertEqual(len(fam), extremal_count(k), k)
            self.assertEqual(len(set(fam)), len(fam), k)
            self.assertTrue(all(is_valid(c, k) for c in fam), k)
            self.assertTrue(all(is_admissible(c, k) for c in fam), k)

    def test_ordinary_free_positions(self):
        k = 7
        free = free_positions_ordinary(k)
        base = ordinary_coloring(k)
        for pos in range(1, len(base) + 1):
            for c in (R, B, G):
                if c == base[pos - 1]:
                    continue
                flipped = base[:pos - 1] + (c,) + base[pos:]
                if pos in free:
                    self.assertTrue(is_valid(flipped, k), (pos, c))
                else:
                    self.assertFalse(is_valid(flipped, k), (pos, c))

    def test_mod5_iff_conditions(self):
        rng = random.Random(20261220)
        for k in (3, 4, 5, 6, 7, 8):
            for _ in range(60):
                alpha = rng.choice([a for a in range(1, 5 * k - 3) if a % 5])
                beta = rng.randrange(alpha + 1, 5 * k - 1)
                gamma = rng.randrange(beta + 1, 5 * k)
                if beta % 5 != (3 * alpha) % 5 or gamma % 5 != (4 * alpha) % 5:
                    continue
                col = mod5_coloring(k, alpha, beta, gamma)
                cond = all(mod5_conditions(k, alpha, beta, gamma).values())
                self.assertEqual(is_valid(col, k), cond,
                                 (k, alpha, beta, gamma))

    def test_optimal_triple_reaches_extremal_length(self):
        for k in range(2, 16):
            alpha, beta, gamma = optimal_triple(k)
            col = mod5_coloring(k, alpha, beta, gamma)
            self.assertEqual(len(col), extremal_length(k), k)
            self.assertTrue(is_valid(col, k), k)

    def test_type4_conditions_iff_valid_k6(self):
        domains = type4_domains(6)
        multi = [v for v in sorted(domains) if len(domains[v]) > 1]
        base = {v: domains[v][0] for v in domains}
        checked = valid = 0
        for choice in product(*(domains[v] for v in multi)):
            col = dict(base)
            col.update(zip(multi, choice))
            col = tuple(col[v] for v in sorted(col))
            cond = all(type4_conditions(6, col).values())
            self.assertEqual(is_valid(col, 6), cond, word_of(col))
            checked += 1
            valid += cond
        self.assertEqual((checked, valid), (4096, 99))

    def test_type4_subset_count_matches_formula(self):
        for k in (6, 16):
            self.assertEqual(count_type4_by_subsets(k),
                             type_counts(k)["type4"] // 2)

    def test_type5_sample_k11_and_type4_sample_k16(self):
        for col in islice(enumerate_type5(11), 50):
            self.assertTrue(is_valid(col, 11))
        for col in islice(enumerate_type4(16), 50):
            self.assertTrue(is_valid(col, 16))

    def test_extension_sums(self):
        for k, family in ((7, "ordinary"), (6, "type5"), (6, "type4"),
                          (11, "type5")):
            base = next(c for c in extremal_family(k)
                        if (min(v for v in range(1, len(c) + 1)
                                if c[v - 1] == G) == (4 if family == "type4"
                                                      else 5)))
            for colour, summands in extension_sums(k, family).items():
                self.assertEqual(sum(summands), extremal_length(k) + 1)
                self.assertTrue(all(base[s - 1] == colour
                                    for s in summands),
                                (k, family, colour, summands))

    def test_no_extremal_extends(self):
        for k in range(2, 8):
            for col in extremal_family(k):
                for c in (R, B, G):
                    self.assertFalse(is_valid(col + (c,), k))


class TestWitnesses(unittest.TestCase):
    def test_table16_table17(self):
        expected = {2: (2, 10), 3: (1, 19), 4: (3, 25), 5: (15, 31),
                    6: (4, 43), 7: (11, 49), 8: (1, 65), 9: (11, 67)}
        for k, (count, least) in expected.items():
            w = lemma71_coloring(k)
            self.assertEqual(len(w), threshold(k))
            self.assertTrue(is_sum_free_mask(class_mask(w, R)))
            self.assertTrue(is_sum_free_mask(class_mask(w, B)))
            stats = green_solution_stats(w, k)
            self.assertEqual((stats["count"], stats["least_total"],
                              stats["exceptions"]), (count, least, 0), k)
            self.assertFalse(has_few_singleton_green_solution(w, k))

    def test_lemma71_construction_large_k(self):
        for k in range(10, 31):
            w = lemma71_coloring(k)
            self.assertEqual(len(w), 9 * k - 4)
            self.assertTrue(is_sum_free_mask(class_mask(w, R)), k)
            self.assertTrue(is_sum_free_mask(class_mask(w, B)), k)
            self.assertFalse(has_few_singleton_green_solution(w, k), k)
            # explicit green solution inside [S - 1]
            self.assertTrue(enumerate_green_solutions(
                w[:threshold(k) - 1], k), k)

    def test_partitions_without_two_ones_fail(self):
        for k in range(3, 10):
            w = lemma71_coloring(k)[:extremal_length(k)]
            self.assertTrue(enumerate_green_solutions(w, k), k)
            for lam in partitions_at_most(k, 3):
                if sum(1 for p in lam if p == 1) < 2:
                    self.assertTrue(passes_test(w, lam), (k, lam))

    def test_mod11_witness(self):
        for k in (6, 7, 8, 9, 17, 18, 19, 20):
            w = mod11_coloring(threshold(k))
            self.assertTrue(is_sum_free_mask(class_mask(w, R)), k)
            self.assertTrue(is_sum_free_mask(class_mask(w, B)), k)
            lam = tuple(sorted((k - 2, 1, 1), reverse=True))
            self.assertTrue(passes_test(w, lam), k)
            if k % 11 in (8, 9):
                lam3 = tuple(sorted((k - 3, 1, 1, 1), reverse=True))
                self.assertTrue(passes_test(w, lam3), k)
            self.assertTrue(enumerate_green_solutions(
                w[:extremal_length(k)], k), k)

    def test_appendix_obstruction(self):
        for k in range(7, 31):
            w = appendix_coloring(k)
            self.assertTrue(is_sum_free_mask(class_mask(w, R)), k)
            self.assertTrue(is_sum_free_mask(class_mask(w, B)), k)
            self.assertFalse(has_few_singleton_green_solution(w, k), k)

    def test_restricted_partitions_shape(self):
        self.assertEqual(restricted_partitions(3), [(1, 1, 1)])
        self.assertEqual(restricted_partitions(5), [(3, 1, 1)])
        self.assertEqual(restricted_partitions(11), [(9, 1, 1), (7, 3, 1)])


class TestClauses(unittest.TestCase):
    def test_initial_clause_counts_table4(self):
        paper = {2: 646, 3: 1677, 4: 2543, 6: 6143, 7: 9297,
                 8: 11438, 9: 13903}
        for u, initial in paper.items():
            k = u + 1
            counts = support_clause_counts(k, extremal_length(k))
            self.assertEqual(counts["initial"], initial, u)


if __name__ == "__main__":
    unittest.main()

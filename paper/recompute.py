#!/usr/bin/env python3
"""Exact-arithmetic verifier for findings/fibonacci-sum-permutations/paper/draft4/.

Uses Python 3 standard-library integer and rational arithmetic only
(0 floats, 0 complex literals, 0 ast.Div operators).
"""

# Standard Library
import argparse
import ast
from fractions import Fraction
import pathlib
import re

HERE = pathlib.Path(__file__).resolve().parent
DEFAULT_TEX = HERE.joinpath('hughes-fibonacci-sum-permutations-draft4.tex')


def check_self_zero_float():
    """Verify this script contains 0 floats, 0 complex, and 0 ast.Div."""
    src = pathlib.Path(__file__).read_text(encoding='utf-8')
    tree = ast.parse(src)
    floats = 0
    complexes = 0
    divs = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant):
            if isinstance(node.value, float):
                floats += 1
            elif isinstance(node.value, complex):
                complexes += 1
        elif isinstance(node, ast.Div):
            divs += 1
    assert floats == 0, f'Found {floats} float constants'
    assert complexes == 0, f'Found {complexes} complex constants'
    assert divs == 0, f'Found {divs} ast.Div operators'
    return floats, complexes, divs


def fib_seq(n_max):
    """Return [F_0, F_1, ..., F_{n_max}]."""
    out = [0, 1]
    while len(out) <= n_max:
        out.append(out[-1] + out[-2])
    return out


def lucas_seq(n_max):
    """Return [L_0, L_1, ..., L_{n_max}]."""
    out = [2, 1]
    while len(out) <= n_max:
        out.append(out[-1] + out[-2])
    return out


def layman_w(n_max, fibs):
    """Return [w_0, w_1, ..., w_{n_max}]."""
    out = [0, 1, 2]
    for n in range(3, n_max + 1):
        out.append(fibs[n + 2] - out[n - 2] - 1)
    return out


def hajnal_m4(k_max, fibs):
    """Return [M4(0), ..., M4(k_max)]."""
    out = [0, 0, fibs[2], fibs[3]]
    for k in range(4, k_max + 1):
        out.append(fibs[k] + out[k - 4])
    return out


def fib_list_up_to(limit):
    """Return sorted distinct positive Fibonacci numbers <= limit."""
    out, a, b = [1], 1, 2
    while b <= limit:
        out.append(b)
        a, b = b, a + b
    return out


def count_dp(k, weights=None):
    """Exact row-by-row bitmask DP for weighted Fibonacci-sum permutations."""
    fset = set(fib_list_up_to(2 * k))
    opts = {
        i: [j for j in range(1, k + 1) if i + j in fset]
        for i in range(1, k + 1)
    }
    states = {0: Fraction(1) if weights is not None else 1}
    for i in range(1, k + 1):
        nxt = {}
        for mask, val in states.items():
            for j in opts[i]:
                bit = 1 << j
                if not (mask & bit):
                    v = val if weights is None else val * weights[i + j]
                    nxt[mask | bit] = nxt.get(mask | bit, 0) + v
        states = nxt
    return sum(states.values())


def frac_div(num, den):
    """Exact Fraction division without ast.Div."""
    return Fraction(
        num.numerator * den.denominator,
        num.denominator * den.numerator,
    )


def count_reduce(k):
    """Exact unweighted a(k): the DP itself for k <= 12, and from k = 13 on
    rational block reduction to a smaller weighted count for the same DP."""
    if k == 0:
        return 1
    if k <= 12:
        return int(count_dp(k))
    vals = fib_list_up_to(max(2 * k, 2))
    w = {s: Fraction(1) for s in vals}
    out = Fraction(1)
    cur = k
    while cur >= 12:
        fvals = fib_list_up_to(2 * cur)
        f_hi, g_hi, h_hi, i_hi, j_hi = (
            fvals[-1],
            fvals[-2],
            fvals[-3],
            fvals[-4],
            fvals[-5],
        )
        if g_hi <= cur:
            out *= w[f_hi] ** (2 * (cur - g_hi) + i_hi + 1)
            w = dict(w)
            w[i_hi] = w[i_hi] + frac_div(w[g_hi] ** 2, w[f_hi])
            cur = f_hi - cur - 1
        else:
            out *= w[g_hi] ** (2 * (g_hi - cur - 1) + j_hi + 1)
            out *= w[f_hi] ** (2 * cur - f_hi + 1)
            w = dict(w)
            w[i_hi] = w[i_hi] + frac_div(w[g_hi] ** 2, w[f_hi])
            w[j_hi] = w[j_hi] + frac_div(w[h_hi] ** 2, w[g_hi])
            cur = cur - h_hi
    if cur > 0:
        out *= count_dp(cur, w)
    assert out.denominator == 1
    return out.numerator


def is_valid_perm(perm, fset):
    """Check whether 1-indexed tuple perm is a valid Fib-sum permutation."""
    k = len(perm)
    if sorted(perm) != list(range(1, k + 1)):
        return False
    return all((i + 1) + perm[i] in fset for i in range(k))


def smallest_shortfall(counts, scale=10 ** 60):
    """Return the k in 2..40 whose a(k)^(1/k) falls short of the previous
    maximum by the smallest positive amount, with exact comparisons of
    powers and integer roots of a(k) * scale^k for the amounts."""
    def root(k):
        # Largest r with r^k <= a(k) * scale^k.
        target, lo, hi = counts[k] * scale ** k, scale, 2 * scale
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if mid ** k <= target:
                lo = mid
            else:
                hi = mid
        return lo

    best, records, gaps = 1, [], []
    for k in range(2, 41):
        here, top = counts[k] ** best, counts[best] ** k
        if here > top:
            best = k
            records.append(k)
        elif here < top:
            gaps.append((root(best) - root(k), k))
    assert records == [4, 7, 12, 20, 33]
    gaps.sort()
    assert gaps[1][0] - gaps[0][0] > 2
    return gaps[0][1]


def verify_section1_box(tex_text):
    """Extract and execute the framed Section 1 pythonbox Verbatim code."""
    matches = re.findall(
        r'\\begin\{Verbatim\}(?:\[[^\]]*\])?\n(.*?)\\end\{Verbatim\}',
        tex_text,
        re.S,
    )
    assert len(matches) == 1, f'Expected 1 Verbatim Python box, got {len(matches)}'
    code = matches[0].rstrip('\n')
    lines = code.splitlines()
    assert 5 <= len(lines) <= 10, f'Expected 5-10 lines, got {len(lines)}'
    ns = {}
    exec(compile(code, '<sec1_box>', 'exec'), ns, ns)
    return len(lines)


def extract_table_rows(tex_text, label):
    """Return data rows (between \\midrule and \\hcsbottomrule) of a table."""
    pat = (
        r'\\label\{' + re.escape(label) + r'\}.*?'
        r'\\midrule\n(.*?)\\hcsbottomrule'
    )
    m = re.search(pat, tex_text, re.S)
    assert m is not None, f'Table {label} not found'
    block = m.group(1)
    raw_rows = []
    cur = []
    for line in block.splitlines():
        s = line.strip()
        if not s or s == r'\midrule':
            continue
        cur.append(s)
        if s.endswith(r'\\'):
            joined = ' '.join(cur)
            raw_rows.append(joined[:-2].strip())
            cur = []
    return raw_rows


def verify_tables(tex_text, counts, fibs, lucas, w_seq, m4_seq):
    """Parse and verify every row and numeric column of Tables 1-2."""
    # Table 1: tab:small-counts (k = 1..16)
    rows1 = extract_table_rows(tex_text, 'tab:small-counts')
    assert len(rows1) == 16, f'Table 1 expected 16 rows, got {len(rows1)}'
    fset = set(fib_list_up_to(40))
    for idx, row in enumerate(rows1, 1):
        cols = [c.strip() for c in row.split('&')]
        assert len(cols) == 5
        k = int(cols[0])
        ak = int(cols[1])
        fj = int(cols[2])
        ek = int(cols[3])
        assert k == idx
        assert ak == counts[k]
        j_true = max(j for j in range(3, 15) if fibs[j] <= 2 * k)
        assert fj == fibs[j_true]
        in_true = [s for s in sorted(fset) if k < s <= 2 * k]
        ek_true = sum(counts[s - k - 1] for s in in_true)
        assert ek == ek_true

    # Table 2: tab:lucas-table (n = 1..12)
    rows2 = extract_table_rows(tex_text, 'tab:lucas-table')
    assert len(rows2) == 12, f'Table 2 expected 12 rows, got {len(rows2)}'
    for idx, row in enumerate(rows2, 1):
        cols = [int(c.strip()) for c in row.split('&')]
        assert len(cols) == 7
        n, wn, fn3, ln3, rn, m1, m2 = cols
        assert n == idx
        assert wn == w_seq[n] == m4_seq[n + 1]
        assert fn3 == fibs[n + 3]
        assert ln3 == lucas[n + 3]
        assert rn == ln3 - 5 * wn
        assert m1 == fn3 ** 2 - 5 * wn ** 2 > 0
        assert m2 == 5 * (wn + 1) ** 2 - fn3 ** 2 > 0
    return len(rows1), len(rows2)


def run_negative_mutations(counts, fibs, lucas, w_seq, m4_seq):
    """Run 6 genuine negative-control mutations."""
    results = []

    # 1. mut_w_recurrence: omit -1 in w_{n+2} = F_{n+4} - w_n - 1
    w_bad = [0, 1, 2]
    for n in range(3, 10):
        w_bad.append(fibs[n + 2] - w_bad[n - 2])
    assert w_bad[3] == 4 and m4_seq[4] == 3 and w_bad[3] != m4_seq[4]
    results.append(('mut_w_recurrence', f'w_bad[3]={w_bad[3]} != M4(4)=3'))

    # 2. mut_step_drop_scale_and_noI: drop BOTH lower scale bound H <= 2*t
    #    AND avoidance of sum I -> k=6, t=1 satisfies every retained premise
    #    of the Step Lemma while failing both dropped premises and a(6) != 1.
    j_m, k_m, t_m = 3, 6, 1
    I_m, H_m, G_m, F_m = fibs[j_m], fibs[j_m + 1], fibs[j_m + 2], fibs[j_m + 3]
    assert j_m >= 3 and G_m <= k_m and 2 * k_m < F_m + G_m
    assert t_m == F_m - 1 - k_m and t_m >= 1 and 2 * t_m < G_m
    assert counts[t_m] == 1
    assert not (H_m <= 2 * t_m)  # dropped lower scale bound fails (3 > 2)
    assert 1 + 1 == I_m  # unique perm on [1] uses forbidden sum I = 2
    assert counts[k_m] == 2  # conclusion a(k) = 1 fails
    results.append((
        'mut_step_drop_scale_and_noI',
        'j=3,k=6,t=1: retained premises hold; H<=2t (3>2) & no-I fail; a(6)=2',
    ))

    # 3. mut_lucas_shift: tighten upper bound 5*w_n+4 -> 5*w_n+3 fails at n=4
    assert lucas[7] == 29 and 5 * w_seq[4] + 3 == 28 and lucas[7] > 28
    results.append(('mut_lucas_shift', 'n=4: L_7=29 > 5*w_4+3=28'))

    # 4. mut_floor_ceil: replace floor by ceil (w_n + 1) fails square sandwich
    assert 5 * (w_seq[1] + 1) ** 2 == 20 > 9 == fibs[4] ** 2
    results.append(('mut_floor_ceil', 'n=1: 5*2^2=20 > 9=F_4^2'))

    # 5. mut_k6_unique: claim a(6) = 1 refuted by explicit witnesses
    fset = set(fib_list_up_to(20))
    p6a = (1, 6, 5, 4, 3, 2)
    p6b = (4, 6, 5, 1, 3, 2)
    assert is_valid_perm(p6a, fset) and is_valid_perm(p6b, fset) and p6a != p6b
    results.append(('mut_k6_unique', 'p6a != p6b both valid on [6]'))

    # 6. mut_two_fib_bound: claim a(k)=1 with two Fibs in (k, 2k] fails k=4
    assert (4 < 5 < 8 <= 8) and counts[4] == 2
    results.append(('mut_two_fib_bound', 'k=4: s1=5, s2=8 in (4,8], a(4)=2'))

    return results


def run_all(tex_path):
    """Run all verifications and return audited text receipt."""
    floats, complexes, divs = check_self_zero_float()
    tex_text = pathlib.Path(tex_path).read_text(encoding='utf-8')
    box_lines = verify_section1_box(tex_text)

    fibs = fib_seq(120)
    lucas = lucas_seq(120)
    w_seq = layman_w(105, fibs)
    m4_seq = hajnal_m4(106, fibs)

    counts = [1] + [count_reduce(k) for k in range(1, 41)]
    for k in range(1, 21):
        dp_val = count_dp(k)
        assert dp_val == counts[k], f'Mismatch at k={k}: {dp_val}!={counts[k]}'

    unique_40 = [k for k in range(1, 41) if counts[k] == 1]
    assert unique_40 == w_seq[1:9] == [1, 2, 3, 5, 9, 15, 24, 39]

    fset20 = set(fib_list_up_to(20))
    for perm in (
        (1, 3, 2, 4),
        (4, 3, 2, 1),
        (1, 6, 5, 4, 3, 2),
        (4, 6, 5, 1, 3, 2),
        (2, 1, 10, 9, 8, 7, 6, 5, 4, 3),
        (7, 6, 10, 9, 8, 2, 1, 5, 4, 3),
    ):
        assert is_valid_perm(perm, fset20)

    assert w_seq[0] + w_seq[2] + 1 == fibs[4]
    assert w_seq[4] == fibs[5] + w_seq[0]
    for m in range(101):
        sign = 1 if m % 2 == 0 else -1
        assert lucas[m + 1] == fibs[m] + fibs[m + 2]
        assert lucas[m + 4] == lucas[m] + 5 * fibs[m + 2]
        assert fibs[m] * fibs[m + 2] - fibs[m + 1] ** 2 == -sign
        assert lucas[m] ** 2 - 5 * fibs[m] ** 2 == 4 * sign
    for n in range(1, 101):
        assert m4_seq[n + 1] == w_seq[n]
        assert w_seq[n] + w_seq[n + 2] + 1 == fibs[n + 4]
        assert w_seq[n + 4] == fibs[n + 5] + w_seq[n]
        assert fibs[n + 1] <= w_seq[n]
        assert w_seq[n] + 1 <= fibs[n + 2] <= 2 * w_seq[n] < fibs[n + 3]
        if n >= 3:
            assert 2 * w_seq[n] + 2 <= fibs[n + 3]
        res = lucas[n + 3] - 5 * w_seq[n]
        expected_res = (4, 2, 1, 3)[n % 4]
        assert res == expected_res
        assert 5 * w_seq[n] + 1 <= lucas[n + 3] <= 5 * w_seq[n] + 4
        assert (
            5 * w_seq[n] ** 2
            < fibs[n + 3] ** 2
            < 5 * (w_seq[n] + 1) ** 2
        )

    assert counts[19] == 96 and counts[12] == 20 and counts[20] == 200 and counts[33] == 10800
    assert 96 ** 12 < 20 ** 19
    challenger = smallest_shortfall(counts)
    assert challenger == 19

    t1, t2 = verify_tables(
        tex_text, counts, fibs, lucas, w_seq, m4_seq
    )
    muts = run_negative_mutations(counts, fibs, lucas, w_seq, m4_seq)

    lines = [
        'recompute.py exact-arithmetic verification receipt (draft4)',
        f'ast_audit: floats={floats} complex={complexes} ast.Div={divs}',
        f'section1_box_verbatim: PASS ({box_lines} lines)',
        'exact_counts_k13_to_20: PASS (DP == reduction with DP base; '
        'k <= 12 by DP alone)',
        f'exact_counts_k1_to_40: {counts[1:]}',
        f'unique_k_le_40: {unique_40}',
        'witnesses_k4_k6_k10: PASS (all 6 explicit permutations valid)',
        'algebraic_identities_to_index_100: PASS (M4=w, w_bounds, w period 4, '
        'L_{m+1}=F_m+F_{m+2}, L_{m+4}=L_m+5F_{m+2}, Cassini, '
        'L_m^2-5F_m^2=4(-1)^m, r_n cycle, Lucas sandwich, integer square '
        'sandwich)',
        f'smallest_positive_shortfall_k2_to_40: k={challenger}',
        f'challenger_k19_exact: 96^12 < 20^19 = {96**12 < 20**19}',
        f'tex_tables_verified: T1={t1} T2={t2} (PASS)',
        f'negative_mutations: {len(muts)}/{len(muts)} CAUGHT',
    ]
    for name, detail in muts:
        lines.append(f'  - {name}: CAUGHT ({detail})')
    lines.append('STATUS: PASS')
    return '\n'.join(lines) + '\n'


def main():
    """CLI entry point."""
    parser = argparse.ArgumentParser(
        description='Exact-arithmetic verifier for fibonacci-sum-permutations draft4.'
    )
    parser.add_argument(
        '-t',
        '--tex',
        default=str(DEFAULT_TEX),
        help='Path to Draft 4 manuscript .tex file.',
    )
    parser.add_argument(
        '-o',
        '--out',
        default=None,
        help='Optional path to also write recompute.out receipt.',
    )
    args = parser.parse_args()
    out_text = run_all(args.tex)
    if args.out:
        pathlib.Path(args.out).write_text(out_text, encoding='utf-8')
    print(out_text, end='')


if __name__ == '__main__':
    main()

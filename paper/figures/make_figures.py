#!/usr/bin/env python3
"""Generate all three 300-DPI body figures for fibonacci-sum-permutations
in the unified hughes-article palette."""

# Standard Library
from fractions import Fraction
import math
from pathlib import Path

# Third Party
import matplotlib
matplotlib.use('Agg')
import matplotlib.patches as mpatches
import matplotlib.pyplot as plt

OUTDIR = Path(__file__).resolve().parent

NAVY = '#1B4F72'
DARK = '#163A54'
GOLD = '#D49B1A'
RED = '#A62626'
TEAL = '#1E7A6D'
TINT = '#DCE9F1'
PALE = '#F4F7FA'
CELL = '#E4ECF2'
RULE = '#A6BCCB'
MUTED = '#4A5568'
INK = '#1A1A1A'

plt.rcParams.update({
    'font.family': 'DejaVu Sans',
    'font.size': 8.8,
    'text.color': INK,
    'axes.labelcolor': INK,
    'xtick.color': MUTED,
    'ytick.color': MUTED,
    'mathtext.fontset': 'stix',
    'pdf.fonttype': 42,
    'axes.spines.top': False,
    'axes.spines.right': False,
})


def fib_list(limit):
    out, a, b = [1], 1, 2
    while b <= limit:
        out.append(b)
        a, b = b, a + b
    return out


def fib(n):
    a, b = 0, 1
    for _ in range(n):
        a, b = b, a + b
    return a


def lucas(n):
    a, b = 2, 1
    for _ in range(n):
        a, b = b, a + b
    return a


def layman_w(n_max):
    w = [0, 1, 2]
    for n in range(3, n_max + 1):
        w.append(fib(n + 2) - w[n - 2] - 1)
    return w


def unique_perm_w(k):
    if k == 0:
        return {}
    s = fib_list(2 * k)[-1]
    t = s - k - 1
    sub = unique_perm_w(t)
    for i in range(t + 1, k + 1):
        sub[i] = s - i
    return sub


def count_dp(k, weights=None):
    fset = set(fib_list(2 * k))
    opts = {i: [j for j in range(1, k + 1) if i + j in fset]
            for i in range(1, k + 1)}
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


def count_exact(k):
    if k <= 12:
        return int(count_dp(k))
    vals = fib_list(max(2 * k, 2))
    w = {s: Fraction(1) for s in vals}
    out = Fraction(1)
    cur = k
    while cur >= 12:
        fvals = fib_list(2 * cur)
        f_hi, g_hi, h_hi, i_hi, j_hi = fvals[-1], fvals[-2], fvals[-3], fvals[-4], fvals[-5]
        if g_hi <= cur:
            out *= w[f_hi] ** (2 * (cur - g_hi) + i_hi + 1)
            w = dict(w)
            w[i_hi] = w[i_hi] + w[g_hi] ** 2 / w[f_hi]
            cur = f_hi - cur - 1
        else:
            out *= w[g_hi] ** (2 * (g_hi - cur - 1) + j_hi + 1)
            out *= w[f_hi] ** (2 * cur - f_hi + 1)
            w = dict(w)
            w[i_hi] = w[i_hi] + w[g_hi] ** 2 / w[f_hi]
            w[j_hi] = w[j_hi] + w[h_hi] ** 2 / w[g_hi]
            cur = cur - h_hi
    if cur > 0:
        out *= count_dp(cur, w)
    assert out.denominator == 1
    return out.numerator


def build_block_reversal():
    """Figure 1: Detour at k=6 and nested Step Lemma lock at k=24=w_7."""
    fig, (ax1, ax2) = plt.subplots(
        1, 2, figsize=(6.75, 3.10), dpi=300, facecolor='white',
        gridspec_kw={'width_ratios': [1.0, 1.25]},
    )
    fig.subplots_adjust(left=0.065, right=0.98, top=0.88, bottom=0.25, wspace=0.20)

    # Panel (a): k = 6 detour
    k1 = 6
    fset1 = set(fib_list(2 * k1))
    ax1.set(xlim=(0.5, k1 + 0.5), ylim=(k1 + 0.5, 0.5), aspect='equal')
    for i in range(1, k1 + 1):
        for j in range(1, k1 + 1):
            if i + j in fset1:
                ax1.add_patch(mpatches.Rectangle(
                    (j - 0.47, i - 0.47), 0.94, 0.94,
                    facecolor=CELL, edgecolor='white', lw=0.9, zorder=1,
                ))
                # Place cell sum in top-right corner to avoid any overlap with markers or detour box
                ax1.text(
                    j + 0.34, i - 0.30, str(i + j),
                    ha='right', va='top', fontsize=6.4, color=MUTED, zorder=2,
                )
    for (r, c) in ((2, 6), (3, 5), (5, 3), (6, 2)):
        ax1.scatter(c, r, s=64, marker='s', facecolor=DARK, edgecolor=DARK, zorder=4)
    for (r, c) in ((1, 1), (4, 4)):
        ax1.scatter(c, r, s=74, marker='o', facecolor=NAVY, edgecolor=DARK, lw=0.9, zorder=5)
    for (r, c) in ((1, 4), (4, 1)):
        ax1.scatter(c, r, s=66, marker='D', facecolor=GOLD, edgecolor=DARK, lw=0.9, zorder=5)
    ax1.add_patch(mpatches.Rectangle(
        (1, 1), 3, 3, fill=False, edgecolor=RED, lw=1.25, ls='--', zorder=3,
    ))
    ax1.set_xticks(range(1, k1 + 1))
    ax1.set_yticks(range(1, k1 + 1))
    ax1.set_xlabel(r'Column $\pi(i)$', fontsize=8.5, labelpad=2)
    ax1.set_ylabel(r'Row $i$', fontsize=8.5, labelpad=2)
    ax1.spines[:].set_visible(False)
    ax1.tick_params(length=0, labelsize=8.0)
    ax1.set_title(r'(a) Detour at $k=6$ ($a(6)=2$)', fontsize=9.0, fontweight='bold', color=DARK, pad=6)

    h_both = plt.Line2D([0], [0], marker='s', color='w', mfc=DARK, ms=5.5, label=r'Forced ($F=8$)')
    h_a = plt.Line2D([0], [0], marker='o', color='w', mfc=NAVY, mec=DARK, ms=6.0, label=r'$\pi_A$ (sums $2,8$)')
    h_b = plt.Line2D([0], [0], marker='D', color='w', mfc=GOLD, mec=DARK, ms=5.5, label=r'$\pi_B$ (detour $G=5$)')
    ax1.legend(
        handles=[h_both, h_a, h_b], loc='upper center', bbox_to_anchor=(0.48, -0.18),
        ncol=2, fontsize=7.4, frameon=True, facecolor='white', edgecolor='#CBD5E1',
        handletextpad=0.3, columnspacing=0.6, borderpad=0.25,
    )

    # Panel (b): k = 24 = w_7
    k2 = 24
    fset2 = set(fib_list(2 * k2))
    p24 = unique_perm_w(k2)
    ax2.set(xlim=(0.4, k2 + 0.6), ylim=(k2 + 0.6, 0.4), aspect='equal')
    for i in range(1, k2 + 1):
        for j in range(1, k2 + 1):
            if i + j in fset2:
                ax2.add_patch(mpatches.Rectangle(
                    (j - 0.45, i - 0.45), 0.90, 0.90,
                    facecolor=CELL, edgecolor='none', zorder=1,
                ))
    ax2.add_patch(mpatches.Rectangle((0.55, 0.55), 9, 9, fill=False, edgecolor=NAVY, lw=1.25, zorder=3))
    ax2.add_patch(mpatches.Rectangle((0.55, 0.55), 3, 3, fill=False, edgecolor=TEAL, lw=1.1, zorder=3))
    ax2.add_patch(mpatches.Rectangle((12.55, 12.55), 9, 9, fill=False, edgecolor=RED, ls='--', lw=1.25, zorder=3))
    sum_colors = {34: DARK, 13: NAVY, 5: TEAL, 2: GOLD}
    for i in range(1, k2 + 1):
        j = p24[i]
        ax2.scatter(j, i, s=16, marker='s', facecolor=sum_colors[i + j], edgecolor='none', zorder=4)

    ax2.text(
        17.0, 11.2, r'$U=[13,21]$' + '\n' + r'sum $F=34$',
        ha='center', va='bottom', fontsize=7.4, color=RED,
        bbox={'boxstyle': 'round,pad=0.2', 'fc': 'white', 'ec': '#E5B8B8', 'lw': 0.7},
    )
    ax2.text(
        5.0, 11.2, r'$L=[1,9]$' + '\n' + r'no sum $8$',
        ha='center', va='top', fontsize=7.4, color=NAVY,
        bbox={'boxstyle': 'round,pad=0.2', 'fc': 'white', 'ec': RULE, 'lw': 0.7},
    )
    ax2.text(
        14.6, 23.0, r'tail $(21,24]\leftrightarrow[10,12]$',
        ha='left', va='center', fontsize=7.2, color=DARK,
        bbox={'boxstyle': 'round,pad=0.2', 'fc': 'white', 'ec': RULE, 'lw': 0.7},
    )
    ax2.set_xticks([1, 3, 9, 13, 21, 24])
    ax2.set_yticks([1, 3, 9, 13, 21, 24])
    ax2.set_xlabel(r'Column $\pi(i)$', fontsize=8.5, labelpad=2)
    ax2.set_ylabel(r'Row $i$', fontsize=8.5, labelpad=2)
    ax2.spines[:].set_visible(False)
    ax2.tick_params(length=0, labelsize=8.0)
    ax2.set_title(r'(b) Unique lock at $k=24=w_7$ (sums $34,13,5,2$)', fontsize=9.0, fontweight='bold', color=DARK, pad=6)

    fig.savefig(OUTDIR / 'block_reversal_and_step.png', dpi=300, facecolor='white')
    plt.close(fig)
    return sorted({i + p24[i] for i in range(1, 25)})


def build_lucas_sandwich():
    """Figure 2: Exact period-4 Lucas residue sandwich and fractional part."""
    n_max = 20
    w = layman_w(n_max)
    ns = list(range(1, n_max + 1))
    residues = [lucas(n + 3) - 5 * w[n] for n in ns]
    fracs = [fib(n + 3) / math.sqrt(5.0) - w[n] for n in ns]
    assert residues[:4] == [2, 1, 3, 4]
    assert all(residues[i] == residues[i % 4] for i in range(n_max))

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(6.75, 2.35), dpi=300, facecolor='white')
    fig.subplots_adjust(left=0.075, right=0.985, top=0.84, bottom=0.19, wspace=0.25)

    mod_colors = {1: NAVY, 2: TEAL, 3: GOLD, 0: RED}

    ax1.axhspan(1, 4, color=TINT, alpha=0.55, zorder=0)
    ax1.axhline(1, color=TEAL, ls='--', lw=0.95, zorder=1)
    ax1.axhline(4, color=TEAL, ls='--', lw=0.95, zorder=1)
    ax1.plot(ns, residues, color=RULE, lw=0.9, zorder=2)
    for n, r in zip(ns, residues):
        ax1.scatter(n, r, s=28, color=mod_colors[n % 4], edgecolor=DARK, lw=0.5, zorder=3)
    ax1.set(xticks=range(2, n_max + 1, 2), yticks=[1, 2, 3, 4], ylim=(0.35, 4.75))
    ax1.set_xlabel(r'$n$', fontsize=8.5, labelpad=2)
    ax1.set_ylabel(r'$r_n = L_{n+3} - 5w_n$', fontsize=8.5, labelpad=2)
    ax1.spines[['left', 'bottom']].set_color(RULE)
    ax1.tick_params(length=2, labelsize=8.0)
    ax1.grid(axis='x', ls=':', color=RULE, alpha=0.5)
    ax1.text(
        10.5, 4.42, r'Exact 4-cycle $(2,1,3,4)$',
        ha='center', va='center', fontsize=7.6, color=DARK,
        bbox={'boxstyle': 'round,pad=0.18', 'fc': 'white', 'ec': RULE, 'lw': 0.6},
    )
    ax1.set_title(r'(a) Period-4 Lucas Sandwich $1 \leq r_n \leq 4$', fontsize=8.8, fontweight='bold', color=DARK, pad=5)

    ax2.axhspan(0.0, 1.0, color=PALE, alpha=0.85, zorder=0)
    ax2.axhline(0.0, color=RED, ls='-', lw=1.0, zorder=1)
    ax2.axhline(1.0, color=RED, ls='-', lw=1.0, zorder=1)
    for lvl in (0.2, 0.4, 0.6, 0.8):
        ax2.axhline(lvl, color=RULE, ls=':', lw=0.7, zorder=1)
    ax2.plot(ns, fracs, color=RULE, lw=0.9, zorder=2)
    for n, f in zip(ns, fracs):
        ax2.scatter(n, f, s=26, color=mod_colors[n % 4], edgecolor=DARK, lw=0.5, zorder=3)
    ax2.set(xticks=range(2, n_max + 1, 2), yticks=[0.0, 0.2, 0.4, 0.6, 0.8, 1.0], ylim=(-0.08, 1.10))
    ax2.set_xlabel(r'$n$', fontsize=8.5, labelpad=2)
    ax2.set_ylabel(r'$(F_{n+3}/\sqrt{5}) - w_n$', fontsize=8.5, labelpad=2)
    ax2.spines[['left', 'bottom']].set_color(RULE)
    ax2.tick_params(length=2, labelsize=8.0)
    ax2.grid(axis='x', ls=':', color=RULE, alpha=0.5)
    ax2.text(
        11.5, 0.94, r'Limit cycle $(0.4,0.2,0.6,0.8)$',
        ha='center', va='center', fontsize=7.6, color=DARK,
        bbox={'boxstyle': 'round,pad=0.18', 'fc': 'white', 'ec': RULE, 'lw': 0.6},
    )
    ax2.set_title(r'(b) Fractional Part Strictly in $(0,1)$', fontsize=8.8, fontweight='bold', color=DARK, pad=5)

    fig.savefig(OUTDIR / 'lucas_sandwich_and_floor.png', dpi=300, facecolor='white')
    plt.close(fig)
    return min(fracs), max(fracs)


def build_counts_and_rates():
    """Figure 3: Exact counts log2 a(k) and empirical growth rates a(k)^(1/k) for k <= 40."""
    ks = list(range(1, 41))
    counts = [count_exact(k) for k in ks]
    log2_vals = [math.log2(c) for c in counts]
    rates = [c ** (1.0 / k) for k, c in zip(ks, counts)]
    unique_ks = [k for k, c in zip(ks, counts) if c == 1]
    assert unique_ks == [1, 2, 3, 5, 9, 15, 24, 39]

    record_ks = []
    best = 1.0
    for k, r in zip(ks, rates):
        if k > 1 and r > best:
            record_ks.append(k)
            best = r
    assert record_ks == [4, 7, 12, 20, 33]

    fig, (ax1, ax2) = plt.subplots(2, 1, figsize=(4.15, 3.15), dpi=300, sharex=True, facecolor='white')
    fig.subplots_adjust(left=0.125, right=0.975, top=0.91, bottom=0.12, hspace=0.28)

    for idx, j in enumerate(range(3, 12)):
        lo = max(1, (fib(j) + 1) // 2)
        hi = min(40, (fib(j + 1) - 1) // 2)
        if lo <= 40 and idx % 2 == 1:
            ax1.axvspan(lo - 0.5, hi + 0.5, color=PALE, zorder=0)
            ax2.axvspan(lo - 0.5, hi + 0.5, color=PALE, zorder=0)

    ax1.vlines(ks, 0, log2_vals, color=RULE, lw=0.85, zorder=2)
    other_ks = [k for k in ks if k not in unique_ks]
    ax1.scatter(other_ks, [log2_vals[k - 1] for k in other_ks], s=14, color=NAVY, zorder=3, label=r'$a(k)\geq 2$')
    ax1.scatter(unique_ks, [0] * len(unique_ks), s=28, color=RED, edgecolor=DARK, lw=0.6, zorder=4,
                label=r'Unique $a(w_n)=1$')
    for k in (1, 5, 9, 15, 24, 39):
        ax1.annotate(str(k), (k, 0), xytext=(0, -7), textcoords='offset points',
                     ha='center', va='top', fontsize=7.0, fontweight='bold', color=RED)
    ax1.set(ylim=(-3.3, 15.6), yticks=[0, 5, 10, 15])
    ax1.set_ylabel(r'$\log_2 a(k)$', fontsize=8.2)
    ax1.spines[['left', 'bottom']].set_color(RULE)
    ax1.tick_params(length=2, labelsize=7.8)
    ax1.grid(axis='y', ls=':', color=RULE, alpha=0.5)
    ax1.legend(loc='upper left', fontsize=7.4, frameon=True, facecolor='white', edgecolor='#CBD5E1', ncol=2)
    ax1.set_title(r'(a) Counts $a(k)$ Across Scales $F_j \leq 2k < F_{j+1}$',
                  fontsize=8.4, fontweight='bold', color=DARK, pad=4)

    ax2.plot(ks, rates, color=RULE, lw=0.85, zorder=2)
    ax2.scatter(ks, rates, s=12, color=MUTED, zorder=3)
    rec_rates = [rates[k - 1] for k in record_ks]
    ax2.scatter(record_ks, rec_rates, s=30, marker='D', color=GOLD, edgecolor=DARK, lw=0.6, zorder=4,
                label=r'Records $F_j-1$ (open)')
    for k, r in zip(record_ks, rec_rates):
        ax2.annotate(f'${k}$', (k, r), xytext=(0, 5), textcoords='offset points',
                     ha='center', va='bottom', fontsize=7.2, fontweight='bold', color=DARK)
    ax2.scatter([19], [rates[18]], s=26, marker='^', color=TEAL, edgecolor=DARK, lw=0.6, zorder=4,
                label=r'Challenger $k=19$')
    ax2.annotate(r'$19$', (19, rates[18]), xytext=(4, -9), textcoords='offset points',
                 ha='left', va='top', fontsize=7.0, color=TEAL)
    ax2.set(xlim=(0.2, 40.8), ylim=(0.96, 1.50), yticks=[1.0, 1.2, 1.4])
    ax2.set_xlabel(r'$k$', fontsize=8.2, labelpad=2)
    ax2.set_ylabel(r'$a(k)^{1/k}$', fontsize=8.2)
    ax2.spines[['left', 'bottom']].set_color(RULE)
    ax2.tick_params(length=2, labelsize=7.8)
    ax2.grid(axis='y', ls=':', color=RULE, alpha=0.5)
    ax2.legend(loc='upper left', fontsize=7.3, frameon=True, facecolor='white', edgecolor='#CBD5E1', ncol=2)
    ax2.set_title(r'(b) Growth Rate $a(k)^{1/k}$ (Open Conjecture)',
                  fontsize=8.4, fontweight='bold', color=DARK, pad=4)

    fig.savefig(OUTDIR / 'small_cases_and_counts.png', dpi=300, facecolor='white')
    plt.close(fig)
    return unique_ks, record_ks, counts[18], counts[11]


if __name__ == '__main__':
    sums_24 = build_block_reversal()
    min_f, max_f = build_lucas_sandwich()
    uniq_40, recs_40, a19, a12 = build_counts_and_rates()
    out = (
        'All three 300-DPI body figures generated in hughes-article palette.\n'
        f'Figure 1 (block_reversal_and_step.png): k=24=w_7 sums={sums_24}, avoids 21 and 8.\n'
        f'Figure 2 (lucas_sandwich_and_floor.png): n=1..20 frac range=[{min_f:.6f}, {max_f:.6f}].\n'
        f'Figure 3 (small_cases_and_counts.png): unique={uniq_40}, records={recs_40}, a(19)={a19}, a(12)={a12}.\n'
    )
    (OUTDIR / 'make_figures.out').write_text(out, encoding='utf-8')
    print(out.strip())

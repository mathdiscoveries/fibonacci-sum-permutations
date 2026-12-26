#!/usr/bin/env python3
"""Generate 1:1 print-scale 300-DPI Page-1 Hero Graphic for fibonacci-sum-permutations.

Designed directly at placed print dimensions (6.30 in x 1.62 in, 3.89:1 aspect ratio;
placed at width=0.93\\linewidth = 6.30 in -> exact 1.00x font scale) so every label,
tick, and annotation renders at >= 8.0 pt in the compiled PDF.
"""

# Standard Library
from fractions import Fraction
import math
from pathlib import Path

# Third Party
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.gridspec import GridSpec
from matplotlib.patches import Rectangle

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
    'font.size': 8.0,
    'text.color': INK,
    'axes.labelcolor': INK,
    'xtick.color': MUTED,
    'ytick.color': MUTED,
    'mathtext.fontset': 'stix',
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


def main():
    # Exact 1:1 print dimensions: 0.93 * 6.78 in = 6.30 in wide x 1.52 in tall (4.14:1)
    fig = plt.figure(figsize=(6.30, 1.52), dpi=300, facecolor='white')
    outer = GridSpec(
        1, 3, figure=fig,
        width_ratios=[0.82, 0.92, 1.56],
        left=0.055, right=0.988, top=0.81, bottom=0.25, wspace=0.30,
    )

    # ------------------------------------------------------------------
    # Panel (a): k = 6 detour cycle (a(6) = 2)
    # ------------------------------------------------------------------
    ax_a = fig.add_subplot(outer[0])
    k1 = 6
    fset1 = set(fib_list(2 * k1))
    ax_a.set(xlim=(0.5, k1 + 0.5), ylim=(k1 + 0.5, 0.5), aspect='equal')
    for i in range(1, k1 + 1):
        for j in range(1, k1 + 1):
            if i + j in fset1:
                ax_a.add_patch(Rectangle(
                    (j - 0.46, i - 0.46), 0.92, 0.92,
                    facecolor=CELL, edgecolor='white', lw=0.7, zorder=1,
                ))
    # Shared forced cells (sum 8)
    for (r, c) in ((2, 6), (3, 5), (5, 3), (6, 2)):
        ax_a.plot(c, r, 's', ms=3.8, color=DARK, zorder=4)
    # pi_A vs pi_B detour square
    for (r, c) in ((1, 1), (4, 4)):
        ax_a.plot(c, r, 'o', ms=4.2, color=NAVY, zorder=5)
    for (r, c) in ((1, 4), (4, 1)):
        ax_a.plot(c, r, 'D', ms=3.8, color=GOLD, mec=DARK, mew=0.6, zorder=5)
    ax_a.add_patch(Rectangle(
        (1, 1), 3, 3, fill=False, edgecolor=RED, lw=1.1, ls='--', zorder=3,
    ))
    ax_a.set_xticks([1, 4, 6])
    ax_a.set_yticks([1, 4, 6])
    ax_a.set_xlabel(r'$\pi(i)$', fontsize=8.0, labelpad=1.5)
    ax_a.set_ylabel(r'$i$', fontsize=8.0, labelpad=1.5)
    ax_a.spines[:].set_visible(False)
    ax_a.tick_params(length=0, labelsize=8.0, pad=1.5)
    ax_a.set_title('(a) Detour $k=6$', fontsize=8.3, fontweight='bold', color=DARK, pad=4)

    # ------------------------------------------------------------------
    # Panel (b): k = 24 = w_7 nested block lock (a(24) = 1)
    # ------------------------------------------------------------------
    ax_b = fig.add_subplot(outer[1])
    k2 = 24
    fset2 = set(fib_list(2 * k2))
    p24 = unique_perm_w(k2)
    ax_b.set(xlim=(0.4, k2 + 0.6), ylim=(k2 + 0.6, 0.4), aspect='equal')
    for i in range(1, k2 + 1):
        for j in range(1, k2 + 1):
            if i + j in fset2:
                ax_b.add_patch(Rectangle(
                    (j - 0.45, i - 0.45), 0.90, 0.90,
                    facecolor=CELL, edgecolor='none', zorder=1,
                ))
    ax_b.add_patch(Rectangle((0.55, 0.55), 9, 9, fill=False, edgecolor=NAVY, lw=1.0, zorder=3))
    ax_b.add_patch(Rectangle((12.55, 12.55), 9, 9, fill=False, edgecolor=RED, lw=1.0, ls='--', zorder=3))
    sum_colors = {34: DARK, 13: NAVY, 5: TEAL, 2: GOLD}
    for i in range(1, k2 + 1):
        j = p24[i]
        ax_b.plot(j, i, 's', ms=2.1, color=sum_colors[i + j], zorder=4)
    ax_b.text(5.0, 12.3, r'$L$', ha='center', va='top', fontsize=8.0, fontweight='bold', color=NAVY)
    ax_b.text(17.0, 11.4, r'$U$', ha='center', va='bottom', fontsize=8.0, fontweight='bold', color=RED)
    ax_b.set_xticks([1, 9, 24])
    ax_b.set_yticks([1, 9, 24])
    ax_b.set_xlabel(r'$\pi(i)$', fontsize=8.0, labelpad=1.5)
    ax_b.spines[:].set_visible(False)
    ax_b.tick_params(length=0, labelsize=8.0, pad=1.5)
    ax_b.set_title(r'(b) Lock $k=24=w_7$', fontsize=8.3, fontweight='bold', color=DARK, pad=4)

    # ------------------------------------------------------------------
    # Panel (c): Exact counts log2 a(k) across Fibonacci scales (k <= 39)
    # ------------------------------------------------------------------
    ax_c = fig.add_subplot(outer[2])
    ks = list(range(1, 40))
    counts = [count_exact(k) for k in ks]
    log2_vals = [math.log2(c) for c in counts]
    unique_ks = [k for k, c in zip(ks, counts) if c == 1]
    assert unique_ks == [1, 2, 3, 5, 9, 15, 24, 39]

    for idx, j in enumerate(range(3, 11)):
        lo = max(1, (fib(j) + 1) // 2)
        hi = min(39, (fib(j + 1) - 1) // 2)
        if lo <= 39 and idx % 2 == 1:
            ax_c.axvspan(lo - 0.5, hi + 0.5, color=PALE, zorder=0)

    ax_c.grid(axis='y', color=RULE, alpha=0.5, lw=0.5)
    ax_c.set_axisbelow(True)
    ax_c.vlines(ks, 0, log2_vals, color=RULE, lw=0.85, zorder=2)
    other_ks = [k for k in ks if k not in unique_ks]
    ax_c.scatter(other_ks, [log2_vals[k - 1] for k in other_ks], s=11, color=NAVY, zorder=3, label=r'$a\geq 2$')
    ax_c.scatter(unique_ks, [0] * len(unique_ks), s=22, color=RED, edgecolor=DARK, lw=0.5, zorder=4, label=r'$a=1$ ($w_n$)')
    ax_c.set(
        xlim=(0.0, 40.5),
        ylim=(-1.2, 14.8),
        xticks=[1, 9, 15, 24, 39],
        yticks=[0, 5, 10],
    )
    ax_c.set_xlabel(r'$k$ (Layman ticks: $1,9,15,24,39$)', fontsize=8.0, labelpad=1.5)
    ax_c.set_ylabel(r'$\log_2 a(k)$', fontsize=8.0, labelpad=1.5)
    ax_c.spines[['left', 'bottom']].set_color(RULE)
    ax_c.tick_params(length=2, labelsize=8.0, pad=1.5)
    ax_c.legend(
        loc='upper left', frameon=True, facecolor='white', edgecolor='#CBD5E1',
        fontsize=8.0, handletextpad=0.25, columnspacing=0.5, borderpad=0.18, ncol=2,
    )
    ax_c.set_title(r'(c) Unique Locus $a(w_n)=1$', fontsize=8.3, fontweight='bold', color=DARK, pad=4)

    out_png = OUTDIR / 'hero_fibonacci_sum_permutations.png'
    fig.savefig(out_png, dpi=300, facecolor='white')
    plt.close(fig)

    used_24 = sorted({i + p24[i] for i in range(1, 25)})
    out_log = OUTDIR / 'hero_fibonacci_sum_permutations.out'
    out_log.write_text(
        f'hero_fibonacci_sum_permutations.png generated (6.30x1.52 in = 4.14:1, 1:1 print scale, all fonts >= 8.0pt, 300 DPI)\n'
        f'k=6 detour: a(6)=2, forced sum 8, detour sum 5\n'
        f'k=24=w_7 unique sums: {used_24} (avoids 21 and 8)\n'
        f'unique_k_le_39: {unique_ks}\n'
        f'max_count_k33: a(33)={counts[32]}\n',
        encoding='utf-8',
    )
    print(out_log.read_text(encoding='utf-8').strip())


if __name__ == '__main__':
    main()

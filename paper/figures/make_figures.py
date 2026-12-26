"""Generate publication-grade figures for toeplitz-cube-zero-exotic-spectrum (Draft 3)."""

from pathlib import Path
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.patches as mpatches
from matplotlib.colors import ListedColormap
import numpy as np


NAVY = "#1B365D"
TEAL = "#1F7A8C"
GOLD = "#D98A1C"
CRIMSON = "#B8333A"
SLATE = "#64748B"
LIGHT_BG = "#F8FAFC"
GRID_EDGE = "#CBD5E1"


def theorem_r_matrix(p: int, k: int) -> np.ndarray:
    n = p ** k
    M = np.zeros((n, n), dtype=int)
    for i in range(n):
        for j in range(n):
            d = i - j
            if (d - 1) % (p - 1) == 0 and d != 2 - n:
                M[i, j] = (1 - d) % p
    return M


def classify_size(p: int, n: int) -> str:
    if n in (1, 2):
        return "small_excl"
    if n == p or n == 2 * p or (p == 3 and n == 9):
        return "char_excl"
    if n == p * p and p >= 5:
        return "theorem_r"
    if n % p != 0:
        return "rank2"
    return "comb_mul"


def build_hero(outdir: Path) -> None:
    outfile = outdir / "hero_toeplitz_e3_spectrum.png"

    plt.rcParams.update({
        "font.family": "DejaVu Sans",
        "font.size": 9.5,
        "axes.titlesize": 11,
        "axes.labelsize": 9.5,
        "xtick.labelsize": 8.5,
        "ytick.labelsize": 9,
    })

    fig, (ax1, ax2) = plt.subplots(
        1, 2, figsize=(13.6, 3.92),
        gridspec_kw={"width_ratios": [1.88, 1.0], "wspace": 0.24},
        dpi=300,
    )
    fig.patch.set_facecolor("white")

    # ---- Left panel: E3(F) spectrum grid for p = 3, 5, 7, 11 across n = 1..28 ----
    primes = [3, 5, 7, 11]
    n_max = 28
    colors = {
        "small_excl": "#E2E8F0",
        "char_excl": CRIMSON,
        "rank2": NAVY,
        "comb_mul": TEAL,
        "theorem_r": GOLD,
    }

    ax1.set_facecolor("white")
    for row_idx, p in enumerate(primes):
        y = len(primes) - 1 - row_idx
        for n in range(1, n_max + 1):
            cat = classify_size(p, n)
            rect = mpatches.FancyBboxPatch(
                (n - 0.44, y - 0.34), 0.88, 0.68,
                boxstyle="round,pad=0.02,rounding_size=0.10",
                facecolor=colors[cat],
                edgecolor="white",
                linewidth=0.8,
            )
            ax1.add_patch(rect)
            if cat == "char_excl":
                ax1.text(n, y, "\u00d7", ha="center", va="center",
                         color="white", fontsize=11, fontweight="bold")
            elif cat == "small_excl":
                ax1.text(n, y, "\u00d7", ha="center", va="center",
                         color=SLATE, fontsize=9.5, fontweight="bold")
            elif cat == "theorem_r":
                ax1.text(n, y, "R", ha="center", va="center",
                         color="white", fontsize=8.5, fontweight="bold")

    ax1.set_xlim(0.3, n_max + 0.7)
    ax1.set_ylim(-0.65, len(primes) - 0.35)
    ax1.set_xticks([1, 2, 3, 5, 6, 7, 9, 10, 11, 14, 15, 20, 22, 25, 28])
    ax1.set_yticks(range(len(primes)))
    ax1.set_yticklabels([f"$p = {p}$" for p in reversed(primes)], fontweight="bold", color="#1E293B")
    ax1.set_xlabel("Matrix size $n$", fontweight="bold", color="#1E293B", labelpad=6)
    ax1.set_title(
        r"(a) Exact exotic cube-zero spectrum $E_3(\overline{\mathbb{F}}_p)$ for $1 \leq n \leq 28$",
        fontweight="bold", color=NAVY, pad=16,
    )
    for spine in ("top", "right"):
        ax1.spines[spine].set_visible(False)
    ax1.spines["left"].set_color(GRID_EDGE)
    ax1.spines["bottom"].set_color(GRID_EDGE)

    legend_handles = [
        mpatches.Patch(facecolor=NAVY, label="$p$ \u2224 $n$: rank-2 families ($D_n, T_\\rho$)"),
        mpatches.Patch(facecolor=TEAL, label=r"$p \mid n$: multiples & comb $W(n,m)$"),
        mpatches.Patch(facecolor=GOLD, label=r"$n = p^2$ ($p \geq 5$): Theorem R"),
        mpatches.Patch(facecolor=CRIMSON, label=r"Excluded: $\{p, 2p\}$ (and $9$ for $p=3$)"),
        mpatches.Patch(facecolor="#E2E8F0", edgecolor=SLATE, linewidth=0.5, label=r"Trivial: $n \in \{1,2\}$"),
    ]
    ax1.legend(
        handles=legend_handles,
        loc="upper center",
        bbox_to_anchor=(0.5, -0.22),
        ncol=2,
        frameon=False,
        fontsize=8.9,
        columnspacing=1.3,
        handlelength=1.25,
    )

    # ---- Right panel: Theorem R matrix for p = 5, n = 25 ----
    M = theorem_r_matrix(5, 2)
    ax2.set_facecolor(LIGHT_BG)
    cmap_colors = ["#F8FAFC", "#1B365D", "#1F7A8C", "#D98A1C", "#B8333A"]
    cmap = ListedColormap(cmap_colors)
    ax2.imshow(M, cmap=cmap, vmin=-0.5, vmax=4.5, interpolation="nearest", aspect="equal")

    # Highlight the two exotic-minor witness positions: (5, 0) = alpha_5, (0, 15) = beta_10
    for (r, c) in [(5, 0), (0, 15)]:
        outer = mpatches.Rectangle(
            (c - 0.5, r - 0.5), 1.0, 1.0,
            fill=False, edgecolor="#FACC15", linewidth=2.3, zorder=5,
        )
        inner = mpatches.Rectangle(
            (c - 0.5, r - 0.5), 1.0, 1.0,
            fill=False, edgecolor="#111827", linewidth=0.9, zorder=6,
        )
        ax2.add_patch(outer)
        ax2.add_patch(inner)

    # Non-overlapping witness labels placed cleanly OUTSIDE the 25x25 matrix box
    ax2.yaxis.tick_right()
    ax2.yaxis.set_label_position("right")
    ax2.annotate(
        r"$\alpha_5 = 1$",
        xy=(-0.62, 5.0), xytext=(-8.6, 5.0),
        ha="left", va="center",
        fontsize=8.4, fontweight="bold", color="#111827",
        bbox=dict(boxstyle="round,pad=0.20", fc="white", ec="#D98A1C", lw=0.95),
        arrowprops=dict(arrowstyle="-|>", color="#111827", lw=0.95, shrinkA=1, shrinkB=1),
        annotation_clip=False,
        zorder=7,
    )
    ax2.annotate(
        r"$\beta_{10} = 1$",
        xy=(15.0, -0.62), xytext=(15.0, -2.55),
        ha="center", va="bottom",
        fontsize=8.4, fontweight="bold", color="#111827",
        bbox=dict(boxstyle="round,pad=0.18", fc="white", ec="#D98A1C", lw=0.95),
        arrowprops=dict(arrowstyle="-|>", color="#111827", lw=0.95, shrinkA=1, shrinkB=1),
        annotation_clip=False,
        zorder=7,
    )

    ax2.set_xticks([0, 5, 10, 15, 20, 24])
    ax2.set_yticks([0, 5, 10, 15, 20, 24])
    ax2.set_xlabel(r"Column $j$ ($0 \leq j \leq 24$)", fontweight="bold", color="#1E293B", labelpad=5)
    ax2.set_ylabel(r"Row $i$", fontweight="bold", color="#1E293B", labelpad=6)
    ax2.set_title(
        r"(b) Theorem R witness ($p = 5$, $n = 25$ over $\mathbb{F}_5$)",
        fontweight="bold", color=NAVY, pad=36,
    )

    val_handles = [
        mpatches.Patch(facecolor=cmap_colors[v], edgecolor="#CBD5E1", linewidth=0.5, label=f"${v}$")
        for v in range(1, 5)
    ] + [
        mpatches.Patch(facecolor=cmap_colors[1], edgecolor="#FACC15", linewidth=1.8,
                       label=r"Boxed: $\alpha_5, \beta_{10}$")
    ]
    ax2.legend(
        handles=val_handles,
        title=r"Nonzero entries in $\mathbb{F}_5$ ($T^3=0$, $\mathrm{rk}\,T=10$, $\mathrm{rk}\,T^2=5$)",
        title_fontsize=8.3,
        loc="upper center",
        bbox_to_anchor=(0.48, -0.22),
        ncol=5,
        frameon=False,
        fontsize=8.3,
        handlelength=1.05,
        columnspacing=0.85,
    )

    fig.subplots_adjust(left=0.055, right=0.955, top=0.79, bottom=0.29)
    fig.savefig(outfile, dpi=300)
    plt.close(fig)
    print(f"wrote {outfile}")


def build_mechanism_figure(outdir: Path) -> None:
    """Two-panel structural mechanism figure for Sections 2-3."""
    outfile = outdir / "fig_mechanism_split.png"

    plt.rcParams.update({
        "font.family": "DejaVu Sans",
        "font.size": 9.2,
        "axes.titlesize": 10.2,
        "axes.labelsize": 9.2,
        "xtick.labelsize": 8.5,
        "ytick.labelsize": 8.5,
    })

    fig, (ax1, ax2) = plt.subplots(
        1, 2, figsize=(10.8, 3.12),
        gridspec_kw={"width_ratios": [1.05, 1.0], "wspace": 0.28},
        dpi=300,
    )
    fig.patch.set_facecolor("white")

    # ---- Panel (a): Comb W(15, 6) over F_3 residue populations & shift ----
    m = 6
    b = 3  # 15 = 2*6 + 3, so p=3, a=2, b=3, r = m - b = 3
    residues = np.arange(m)
    pops = [3 if t < b else 2 for t in residues]
    bar_colors = ["#CBD5E1" if t < b else TEAL for t in residues]
    bars = ax1.bar(residues, pops, width=0.58, color=bar_colors, edgecolor=NAVY, linewidth=0.9, zorder=3)

    for idx, (rect, pop) in enumerate(zip(bars, pops)):
        mod_lbl = r"$0$" if idx < b else r"$-1$"
        txt_col = SLATE if idx < b else "white"
        ax1.text(
            rect.get_x() + rect.get_width() / 2.0,
            pop - 0.45,
            mod_lbl,
            ha="center", va="center", fontsize=8.8, fontweight="bold", color=txt_col, zorder=4,
        )

    # Separated orthogonal shift connectors from nonzero block {3, 4, 5} into zero block {0, 1, 2}
    for (src, dst, h_top) in [(3, 0, 3.40), (4, 1, 3.72), (5, 2, 4.04)]:
        ax1.plot(
            [src, src, dst], [2.12, h_top, h_top],
            color=CRIMSON, lw=1.25, solid_joinstyle="round", zorder=5,
        )
        ax1.annotate(
            "",
            xy=(dst, 3.09), xytext=(dst, h_top + 0.02),
            arrowprops=dict(arrowstyle="-|>", color=CRIMSON, lw=1.25, shrinkA=0, shrinkB=0),
            zorder=5,
        )
    ax1.text(
        2.5, 4.72,
        r"Shift $t \mapsto t + r \equiv t - 3\;(\mathrm{mod}\;6)$ sends $N_t \neq 0$ into $N_{t+r} \equiv 0$",
        ha="center", va="center", fontsize=8.0, color=CRIMSON, fontweight="bold",
        bbox=dict(boxstyle="round,pad=0.22", fc="#FFF1F2", ec=CRIMSON, lw=0.7),
    )

    ax1.set_xticks(residues)
    ax1.set_xticklabels([f"${t}$" for t in residues])
    ax1.set_ylim(0, 5.25)
    ax1.set_yticks([0, 1, 2, 3])
    ax1.set_xlabel(r"Residue class $t \in \mathbb{Z}/6\mathbb{Z}$", fontweight="bold", color="#1E293B")
    ax1.set_ylabel(r"Class size $N_t$ (mod $3$ inside bar)", fontweight="bold", color="#1E293B")
    ax1.set_title(r"(a) Comb cancellation in $W(15, 6)$ over $\mathbb{F}_3$", fontweight="bold", color=NAVY, pad=9)
    for spine in ("top", "right"):
        ax1.spines[spine].set_visible(False)
    ax1.spines["left"].set_color(GRID_EDGE)
    ax1.spines["bottom"].set_color(GRID_EDGE)
    ax1.grid(axis="y", linestyle=":", alpha=0.55, color=GRID_EDGE, zorder=0)

    # ---- Panel (b): Power sum Sum_{y in F_p^*} y^{-2} mod p across odd primes ----
    primes = [3, 5, 7, 11, 13, 17, 19]
    vals = [sum(pow(y, -2, p) for y in range(1, p)) % p for p in primes]
    xpos = np.arange(len(primes))
    bcols = [CRIMSON if v != 0 else NAVY for v in vals]

    ax2.axhline(0, color=NAVY, linewidth=0.9, zorder=2)
    nz_x = [x for x, v in zip(xpos, vals) if v != 0]
    nz_v = [v for v in vals if v != 0]
    z_x = [x for x, v in zip(xpos, vals) if v == 0]
    ax2.bar(nz_x, nz_v, width=0.52, color=CRIMSON, edgecolor=NAVY, linewidth=0.85, zorder=3)
    ax2.scatter(z_x, [0.0] * len(z_x), s=44, color=NAVY, edgecolor="white", linewidth=0.8, zorder=4, clip_on=False)

    for x, p, v in zip(xpos, primes, vals):
        if v != 0:
            ax2.text(x, v + 0.14, f"${v}$ \u2262 $0$", ha="center", va="bottom",
                     fontsize=8.6, fontweight="bold", color=CRIMSON)
        else:
            ax2.text(x, 0.16, "$0$", ha="center", va="bottom",
                     fontsize=8.6, fontweight="bold", color=NAVY)

    ax2.annotate(
        r"$p - 1 = 2 \mid 2$: off-diag. $(b*b+a*c)(x) = -2S \equiv 2$" + "\n"
        + r"($x \neq 0$), so $R_{3,2}^3 \neq 0$ (and $9 \notin E_3$ by Thm. 5)",
        xy=(0.28, 1.82), xytext=(1.22, 1.92),
        fontsize=7.6, color=CRIMSON, fontweight="bold",
        bbox=dict(boxstyle="round,pad=0.24", fc="#FFF1F2", ec=CRIMSON, lw=0.75),
        arrowprops=dict(arrowstyle="-|>", color=CRIMSON, lw=1.0),
    )
    ax2.text(
        3.65, 0.92,
        "$p \\geq 5 \\Rightarrow p - 1 \\geq 4$ \u2224 $2 \\Rightarrow S = 0$\n"
        r"$\Rightarrow b*b + a*c = 0$ on $\mathbb{F}_p$ and $R_{p,k}^3 = 0$",
        ha="center", va="center", fontsize=7.8, color=NAVY, fontweight="bold",
        bbox=dict(boxstyle="round,pad=0.24", fc="#EFF6FF", ec=NAVY, lw=0.75),
    )

    ax2.set_xticks(xpos)
    ax2.set_xticklabels([f"${p}$" for p in primes])
    ax2.set_ylim(-0.14, 2.65)
    ax2.set_yticks([0, 1, 2])
    ax2.set_xlabel("Odd prime characteristic $p$", fontweight="bold", color="#1E293B")
    ax2.set_ylabel(r"$\sum_{y \in \mathbb{F}_p^\times} y^{-2}\;(\mathrm{mod}\;p)$", fontweight="bold", color="#1E293B")
    ax2.set_title(r"(b) Arithmetic split at $n = p^2$: $p = 3$ vs. $p \geq 5$", fontweight="bold", color=NAVY, pad=9)
    for spine in ("top", "right"):
        ax2.spines[spine].set_visible(False)
    ax2.spines["left"].set_color(GRID_EDGE)
    ax2.spines["bottom"].set_color(GRID_EDGE)
    ax2.grid(axis="y", linestyle=":", alpha=0.55, color=GRID_EDGE, zorder=0)

    fig.subplots_adjust(left=0.08, right=0.98, top=0.87, bottom=0.16)
    fig.savefig(outfile, dpi=300)
    plt.close(fig)
    print(f"wrote {outfile}")


def main() -> None:
    outdir = Path(__file__).resolve().parent
    build_hero(outdir)
    build_mechanism_figure(outdir)


if __name__ == "__main__":
    main()

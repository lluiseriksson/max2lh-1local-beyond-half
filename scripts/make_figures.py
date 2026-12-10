"""Generate 3 publication-grade vector PDF figures for Mission #9 manuscript."""
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from pathlib import Path

OUT = Path(__file__).resolve().parent.parent / "paper"
OUT.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 10,
    "axes.labelsize": 10.5,
    "axes.titlesize": 11,
    "legend.fontsize": 8.8,
    "xtick.labelsize": 9.2,
    "ytick.labelsize": 9.2,
    "figure.dpi": 300,
})


def f1_exact(r):
    r = np.asarray(r, dtype=float)
    out = np.empty_like(r)
    small = r < 1e-5
    one = r > 1.0 - 1e-9
    mid = (~small) & (~one)
    out[small] = (4.0 / (3.0 * np.pi)) * r[small]
    out[one] = 0.5
    rm = r[mid]
    out[mid] = (1.0 / np.pi) * ((2.0 - 1.0 / (rm * rm)) * np.arcsin(rm) + np.sqrt(1.0 - rm * rm) / rm)
    return out


gl_x, gl_w = np.polynomial.legendre.leggauss(16)
ang = 0.25 * np.pi * (gl_x + 1.0)
ang_w = 0.25 * np.pi * gl_w
S_ang = np.sin(ang)
C3_ang = np.cos(ang) ** 3
W_2d = np.outer(ang_w * C3_ang, ang_w * C3_ang)
SS_2d = np.outer(S_ang ** 2, S_ang ** 2)


def w_ratio_k(s0, s1, s2):
    s0, s1, s2 = np.clip([s0, s1, s2], 0.0, 0.9999999)
    D0 = 1.0 - (s0 * s0) * SS_2d
    D1 = 1.0 - (s1 * s1) * SS_2d
    D2 = 1.0 - (s2 * s2) * SS_2d
    inv_prod = 1.0 / np.sqrt(D0 * D1 * D2)
    r0 = (2.0 / np.pi) * np.sum(W_2d * inv_prod / D0)
    r1 = (2.0 / np.pi) * np.sum(W_2d * inv_prod / D1)
    r2 = (2.0 / np.pi) * np.sum(W_2d * inv_prod / D2)
    return r0, r1, r2


# ---------------------------------------------------------------------
# Figure 1: Exact 1-Local Rounding Law f_1(r)/r, Isotropic Schwinger Law,
#           and 1D Weight-Ratio Gap g(s_3) < 21/1000
# ---------------------------------------------------------------------
def make_fig1():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 3.8))
    rs = np.linspace(1e-4, 1.0, 200)
    f1_ratio = f1_exact(rs) / rs
    w_iso = (2.0 / 3.0) * f1_ratio

    ax1.plot(rs, f1_ratio, lw=2.2, color="#1f4e79", label=r"1-local factor $f_1(r)/r \in [4/(3\pi), 1/2]$")
    ax1.plot(rs, w_iso, lw=2.2, ls="--", color="#c0392b", label=r"Isotropic 2-local $W_k(r,r,r)/r = \frac{2}{3} f_1(r)/r$")
    ax1.axhline(4.0 / (3.0 * np.pi), color="#1f4e79", ls=":", lw=1.0, alpha=0.7)
    ax1.axhline(0.5, color="#1f4e79", ls=":", lw=1.0, alpha=0.7)
    ax1.axhline(8.0 / (9.0 * np.pi), color="#c0392b", ls=":", lw=1.0, alpha=0.7)
    ax1.axhline(1.0 / 3.0, color="#c0392b", ls=":", lw=1.0, alpha=0.7)
    ax1.set_xlabel(r"Bloch norm / singular value $r \in [0, 1]$")
    ax1.set_ylabel("Contraction ratio")
    ax1.set_title(r"(a) Exact 1-Local & Isotropic 2-Local Laws")
    ax1.set_xlim(0, 1)
    ax1.set_ylim(0.26, 0.53)
    ax1.grid(alpha=0.25)
    ax1.legend(loc="center left", frameon=True)

    s3s = np.linspace(0.0, 1.0, 100)
    gaps = [w_ratio_k(1.0, 1.0, s3)[0] - w_ratio_k(1.0, 1.0, s3)[2] for s3 in s3s]
    ax2.plot(s3s, gaps, lw=2.3, color="#2e7d32", label=r"$g(\sigma_3) = W_1(1,1,\sigma_3) - W_3(1,1,\sigma_3)/\sigma_3$")
    ax2.axhline(0.021, color="#b71c1c", ls="--", lw=1.5, label=r"Certified upper bound $21/1000 = 0.021$")
    ax2.scatter([0.0], [gaps[0]], color="#b71c1c", zorder=5, s=36)
    ax2.annotate(r"$g(0) \approx 0.02075$", xy=(0.0, gaps[0]), xytext=(0.14, 0.0175),
                 arrowprops=dict(arrowstyle="->", lw=1.0, color="#333333"), fontsize=9)
    ax2.set_xlabel(r"Smallest singular value $\sigma_3 \in [0, 1]$")
    ax2.set_ylabel("Weight-ratio gap")
    ax2.set_title(r"(b) Universal 1D-Reduced Weight-Ratio Gap")
    ax2.set_xlim(0, 1)
    ax2.set_ylim(0, 0.0235)
    ax2.grid(alpha=0.25)
    ax2.legend(loc="lower left", frameon=True)

    fig.tight_layout()
    fig.savefig(OUT / "fig1_1local_and_schwinger.pdf")
    plt.close(fig)


# ---------------------------------------------------------------------
# Figure 2: Per-theta Approximation Ratio Landscape vs World Records
# ---------------------------------------------------------------------
def make_fig2():
    # Exact worst-case per-theta profiles (from Phase B adversarial verification)
    th_grid = np.linspace(0.0, np.pi / 4, 15)
    # Exact R_sgn3d curve from task-4105
    r_sgn_exact = np.array([
        0.5673, 0.5598, 0.5505, 0.5416, 0.5333, 0.5258, 0.5192,
        0.5134, 0.5086, 0.5046, 0.5017, 0.4996, 0.4984, 0.4982, 0.4988
    ])
    # Compute analytic lower bound per theta on dense 3-param + bm boundary grid
    def eval_curve(wb, ws, wm, dm):
        vals = []
        for th in th_grid:
            c = np.cos(2 * th); s = np.sin(2 * th)
            mn = 1e9
            for u in np.linspace(0.1, 1.0, 15):
                tz = 2 * u - 1
                for bm in (0.0, 1.0 - u):
                    for r in (0.6, 0.85, 0.95, 1.0):
                        for ang_a in np.linspace(-0.2, np.pi / 2, 16):
                            bp = u * r * np.cos(ang_a); tp = u * r * np.sin(ang_a)
                            b1 = np.clip(bp + bm, -1, 1); b2 = np.clip(bp - bm, -1, 1)
                            sdp = 0.25 * (1 + c * (b1 + b2) + 2 * s * tp + tz)
                            if sdp < 1e-3:
                                continue
                            g1s = (f1_exact(b1) if b1 >= 0 else 0.5 * b1) + (f1_exact(b2) if b2 >= 0 else 0.5 * b2)
                            T = 2 * s * tp + tz
                            tau1 = abs(2 * tp + tz)
                            s3 = min(1.0, max(0.0, tau1 - 2.0, (abs(T) - 1.0 - s) / s if s > 1e-9 else 0.0))
                            s2 = min(1.0, max(s3, 0.5 * (tau1 - 1.0), (abs(T) - 1.0) / (2 * s) if s > 1e-9 else 0.0))
                            s1 = min(1.0, max(s2, tau1 / 3.0, abs(tz), abs(tp), abs(T) / (1 + 2 * s)))
                            r_min = w_ratio_k(s1, s2, s3)[2]
                            b_1 = 0.5 * (r_min + 1 / 3) * T - 0.5 * (1 / 3 - r_min) * (1 + 2 * s)
                            g_ub = min(1 / 3 - r_min, 0.021)
                            b_2 = (r_min * T if T >= 0 else T / 3) - 0.5 * g_ub * (1 + 2 * s)
                            e_sg = 0.25 * (1 + c * g1s + max(b_1, b_2))
                            bp_lb = -min(np.sqrt(max(0.0, (1 - b1 * b1) * (1 - b2 * b2))), max(0.0, 1 - tz * tz), max(0.0, 1 - tp))
                            e_bl = max(0.0, 0.25 * (1 + c * (b1 + b2) + s * bp_lb + b1 * b2))
                            zb = max(0.0, 0.5 * (2 * tp + tz - 1))
                            e_bell = 0.25 + dm * zb * (1 + 2 * s) * 0.25
                            mn = min(mn, (wb * e_bl + ws * e_sg + wm * e_bell) / sdp)
            vals.append(mn)
        return np.array(vals)

    c_prod = eval_curve(0.0, 1.0, 0.0, 0.8)
    c_d45 = eval_curve(0.11, 0.66, 0.23, 0.8)
    c_d1 = eval_curve(0.10, 0.72, 0.18, 1.0)

    fig, ax = plt.subplots(figsize=(7.6, 4.3))
    ax.plot(th_grid, c_d1, lw=2.3, color="#1b5e20", marker="o", ms=4,
            label=r"3-Way Mixture ($d=1$, Blossom/Bipartite): certified $\geq 54/100$")
    ax.plot(th_grid, c_d45, lw=2.2, color="#1565c0", marker="s", ms=4,
            label=r"3-Way Mixture ($d=4/5$, Star+Triangle): certified $\geq 53/100$")
    ax.plot(th_grid, r_sgn_exact, lw=1.8, ls="-.", color="#6a1b9a",
            label=r"Pure Product $R_{\mathrm{sgn3d}}$ (exact $\min \approx 0.4982$)")
    ax.plot(th_grid, c_prod, lw=1.8, ls="--", color="#ad1457",
            label=r"Pure Product $R_{\mathrm{sgn3d}}$ (analytic LB $\geq 49/100$)")
    ax.axhline(0.500, color="#333333", ls=":", lw=1.4, label=r"Product-state barrier $1/2$ (Parekh--Thompson 2023, no 1-local)")
    ax.axhline(0.328, color="#c62828", ls="--", lw=1.6, label=r"Prior 6-yr record $0.328$ (Hallgren--Lee--Parekh 2020, with 1-local)")
    ax.fill_between(th_grid, 0.500, c_d1, color="#c8e6c9", alpha=0.28)
    ax.set_xlabel(r"Schmidt entanglement angle $\theta \in [0, \pi/4]$  ($\theta=0$: product $|00\rangle$, $\theta=\pi/4$: Bell $|\Phi^+\rangle$)")
    ax.set_ylabel("Worst-case approximation ratio")
    ax.set_title(r"Approximation Landscape Across All Positive-Term 2-Local Hamiltonians with 1-Local Fields")
    ax.set_xlim(0, np.pi / 4)
    ax.set_ylim(0.30, 0.60)
    ax.set_xticks([0, np.pi / 12, np.pi / 6, np.pi / 4])
    ax.set_xticklabels([r"$0$", r"$\pi/12$", r"$\pi/6$", r"$\pi/4$"])
    ax.grid(alpha=0.25)
    ax.legend(loc="lower right", frameon=True, fontsize=8.0)
    fig.tight_layout()
    fig.savefig(OUT / "fig2_approximation_landscape.pdf")
    plt.close(fig)


# ---------------------------------------------------------------------
# Figure 3: Triangular Synergy Breakdown Across All Regimes & Ranks 1-4
# ---------------------------------------------------------------------
def make_fig3():
    regimes = [
        "Product $|00\\rangle$\n($\\theta=0$)",
        "Mixed Cl.\n($|00\\rangle\\!+\\!|11\\rangle$)",
        "Rank-1 Bottleneck\n($\\theta \\approx 0.60$)",
        "Bell $|\\Phi^+\\rangle$\n($\\theta=\\pi/4$)",
        "Rank-2 $Q_2$\n(all $U \\in U(4)$)",
        "Rank-3 $Q_3$\n(all $U \\in U(4)$)",
        "Pure 1-Local\n$h_i \\succeq 0$",
    ]
    r_bloch = [1.000, 0.500, 0.275, 0.250, 0.500, 0.000, 1.000]
    r_sgn3d = [0.577, 0.653, 0.535, 0.500, 0.623, 0.734, 0.750]
    r_bell1 = [0.250, 0.500, 0.731, 1.000, 0.500, 0.500, 0.500]
    r_mix1  = [0.10*b + 0.72*s + 0.18*m for b, s, m in zip(r_bloch, r_sgn3d, r_bell1)]

    x = np.arange(len(regimes))
    w = 0.20
    fig, ax = plt.subplots(figsize=(10.2, 4.1))
    ax.bar(x - 1.5*w, r_bloch, width=w, color="#ff9800", alpha=0.85, label=r"$R_{\mathrm{bloch}}$ (1-local exact)")
    ax.bar(x - 0.5*w, r_sgn3d, width=w, color="#1976d2", alpha=0.88, label=r"$R_{\mathrm{sgn3d}}$ (signed 3D Gaussian)")
    ax.bar(x + 0.5*w, r_bell1, width=w, color="#388e3c", alpha=0.88, label=r"$R_{\mathrm{bell}}(z^{\mathrm{Bell}})$ ($d=1$)")
    ax.bar(x + 1.5*w, r_mix1,  width=w, color="#880e4f", alpha=0.92, label=r"3-Way Mix $(0.10, 0.72, 0.18)$")

    ax.axhline(0.540, color="#880e4f", ls="--", lw=1.4, label=r"Certified global floor $54/100 = 0.540$")
    ax.axhline(0.500, color="#333333", ls=":", lw=1.2, label=r"Product-state barrier $1/2$")
    ax.axhline(0.328, color="#c62828", ls="-.", lw=1.2, label=r"Hallgren--Lee--Parekh (2020) $0.328$")
    ax.set_xticks(x)
    ax.set_xticklabels(regimes, fontsize=8.5)
    ax.set_ylabel("Guaranteed / bottleneck ratio")
    ax.set_title("Triangular Synergy Across All Rank-1 Extremal Regimes, Higher Ranks (2–3), and Pure 1-Local Terms")
    ax.set_ylim(0, 1.08)
    ax.grid(axis="y", alpha=0.25)
    ax.legend(loc="upper center", ncol=4, fontsize=7.6, frameon=True)
    fig.tight_layout()
    fig.savefig(OUT / "fig3_triangular_synergy.pdf")
    plt.close(fig)


if __name__ == "__main__":
    make_fig1()
    make_fig2()
    make_fig3()
    print("Generated 3 vector PDF figures in", OUT, flush=True)

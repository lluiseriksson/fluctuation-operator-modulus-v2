#!/usr/bin/env python3
"""Generate publication-grade vector PDF figures for ARR-2026-1A7WS4SDF0894BPS v2.

Reads exact_tables.json (produced by the AST-audited zero-float verification suite)
and computes dense exact-curve trajectories for visual comparison only; all tabular
and theorem claims in the paper rest strictly on Lean 4.36.0 and src/exact_verify.py.
"""
from __future__ import annotations

import json
import math
import pathlib
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt


def spec_ratio_coupled(L: int, beta: float, gamma: float, periodic: bool = True) -> tuple[float, float, float]:
    n = 1 << L
    spins = np.array([[1 if (s >> i) & 1 else -1 for i in range(L)] for s in range(n)], dtype=float)
    if L == 1:
        esp = np.zeros(n)
    elif periodic:
        esp = sum(spins[:, i] * spins[:, (i + 1) % L] for i in range(L))
    else:
        esp = sum(spins[:, i] * spins[:, i + 1] for i in range(L - 1))
    w = np.exp(gamma * esp)
    sw = np.sqrt(w)
    J = np.exp(beta * (spins @ spins.T))
    K = (sw[:, None] * J) * sw[None, :]
    evals = np.linalg.eigvalsh(K)
    lam = float(evals[-1])
    sg = float(evals[-2])
    Hw = 1.0 / float(np.mean(1.0 / w))
    wmax = float(np.max(w))
    harm_ub = (wmax / Hw) * math.tanh(beta)
    return sg / lam, harm_ub, math.tanh(beta * L)


def main() -> None:
    root = pathlib.Path(__file__).resolve().parent.parent
    fig_dir = root / "figures"
    fig_dir.mkdir(parents=True, exist_ok=True)
    exact = json.loads((root / "data" / "exact_tables.json").read_text(encoding="utf-8"))

    plt.rcParams.update({
        "font.family": "serif",
        "font.size": 9.5,
        "axes.labelsize": 10,
        "axes.titlesize": 10.5,
        "legend.fontsize": 8.5,
        "xtick.labelsize": 9,
        "ytick.labelsize": 9,
        "axes.grid": True,
        "grid.alpha": 0.28,
        "grid.linestyle": "--",
    })

    # Figure 1: Two-panel Phase Dichotomy & Weak-Coupling Harmonic-Ostrowski Dominance
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 4.0), dpi=300)

    Ls = [1, 2, 3, 4, 5, 6]
    ferro_per = [spec_ratio_coupled(L, 0.8, 1.2, True)[0] for L in Ls]
    ferro_open = [spec_ratio_coupled(L, 0.8, 1.2, False)[0] for L in Ls]
    para_per = [spec_ratio_coupled(L, 0.3, 0.4, True)[0] for L in Ls]
    para_open = [spec_ratio_coupled(L, 0.3, 0.4, False)[0] for L in Ls]
    ko_asymp = math.tanh(0.3) * math.exp(0.8)

    ax1.plot(Ls, ferro_per, "o-", color="#b22222", lw=2.0, ms=5.5, label=r"Ordered ($\beta=0.8,\gamma=1.2$, periodic)")
    ax1.plot(Ls, ferro_open, "s--", color="#e06666", lw=1.5, ms=4.5, label=r"Ordered ($\beta=0.8,\gamma=1.2$, open)")
    ax1.plot(Ls, para_per, "D-", color="#1f4e79", lw=2.0, ms=5.0, label=r"Disordered ($\beta=0.3,\gamma=0.4$, periodic)")
    ax1.plot(Ls, para_open, "^--", color="#5b9bd5", lw=1.5, ms=4.5, label=r"Disordered ($\beta=0.3,\gamma=0.4$, open)")
    ax1.axhline(1.0, color="#444444", ls=":", lw=1.1)
    ax1.axhline(ko_asymp, color="#1f4e79", ls=":", lw=1.3, label=rf"$\tanh(0.3)\,e^{{0.8}} \approx {ko_asymp:.4f}$")
    ax1.set_xlabel(r"Spatial extent $L$")
    ax1.set_ylabel(r"Relative modulus $\mathrm{specRatio}(L) = \mathrm{specGap}/\lambda$")
    ax1.set_title(r"(a) Ordered Collapse vs. Disordered Plateau")
    ax1.set_xticks(Ls)
    ax1.set_ylim(0.22, 1.05)
    ax1.legend(loc="lower right", frameon=True, framealpha=0.92)

    # Panel (b): Weak coupling open chain (p=4/3, q=3/4, exp(gamma/2)=26/25)
    beta_w = math.log(4.0 / 3.0)
    gamma_w = 2.0 * math.log(26.0 / 25.0)
    Ls2 = [2, 3, 4, 5, 6]
    ex_w, harm_w, birk_w = [], [], []
    naive_w = []
    for L in Ls2:
        r, h_ub, b_ub = spec_ratio_coupled(L, beta_w, gamma_w, periodic=False)
        ex_w.append(r)
        harm_w.append(h_ub)
        birk_w.append(b_ub)
        naive_w.append(math.exp(2.0 * gamma_w * (L - 1)) * math.tanh(beta_w))

    ax2.plot(Ls2, birk_w, "s--", color="#7f7f7f", lw=1.8, ms=5.0, label=r"Birkhoff bound $\tanh(\beta L)$")
    ax2.plot(Ls2, naive_w, "^:", color="#c55a11", lw=1.6, ms=5.0, label=r"Naive Ostrowski $(w_{\max}/w_{\min})\tanh\beta$")
    ax2.plot(Ls2, harm_w, "o-", color="#2e7d32", lw=2.0, ms=5.5, label=r"Harmonic Ostrowski $(w_{\max}/H(w))\tanh\beta$")
    ax2.plot(Ls2, ex_w, "D-", color="#1f4e79", lw=2.0, ms=5.0, label=r"Exact $\mathrm{specRatio}(L)$")
    ax2.set_xlabel(r"Spatial extent $L$ (open chain, $p=4/3, q=3/4, e^{\gamma/2}=26/25$)")
    ax2.set_ylabel(r"Spectral ratio / upper bound")
    ax2.set_title(r"(b) Harmonic-Mean Ostrowski vs. Birkhoff")
    ax2.set_xticks(Ls2)
    ax2.set_ylim(0.24, 1.02)
    ax2.legend(loc="upper left", frameon=True, framealpha=0.92)

    fig.tight_layout()
    fig.savefig(fig_dir / "fig1_phase_dichotomy_and_ostrowski.pdf", bbox_inches="tight")
    plt.close(fig)

    # Figure 2: Two-panel Strong-Coupling Enclosure & Correlation Decay on L=2 Rational Witness
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 4.0), dpi=300)

    # Panel (a): Strong coupling sandwich at L=3 periodic, beta = 0.8
    gammas = np.linspace(0.6, 3.6, 40)
    p, q = math.exp(0.8), math.exp(-0.8)
    sat = math.tanh(3 * 0.8)
    ex_g, lb_g = [], []
    for g in gammas:
        r, _, _ = spec_ratio_coupled(3, 0.8, float(g), periodic=True)
        ex_g.append(r)
        eps = math.exp(-4.0 * float(g))
        lb_g.append((p**3 - q**3) / (p**3 + q**3 + 6.0 * eps * (p**3)))

    ax1.plot(gammas, [sat] * len(gammas), ":", color="#7f7f7f", lw=1.6, label=r"Saturation ceiling $\tanh(3\beta) \approx 0.9837$")
    ax1.plot(gammas, ex_g, "-", color="#1f4e79", lw=2.2, label=r"Exact $\mathrm{specRatio}(L=3, \beta=0.8, \gamma)$")
    ax1.plot(gammas, lb_g, "--", color="#b22222", lw=2.0, label=r"Theorem 5.4 algebraic lower bound")
    ax1.fill_between(gammas, lb_g, [sat] * len(gammas), color="#1f4e79", alpha=0.09)
    ax1.set_xlabel(r"Spatial coupling $\gamma$ ($L=3$, periodic ring, $\beta=0.8$)")
    ax1.set_ylabel(r"Spectral ratio")
    ax1.set_title(r"(a) Exact Algebraic Strong-Coupling Enclosure")
    ax1.set_ylim(0.55, 1.01)
    ax1.legend(loc="lower right", frameon=True, framealpha=0.92)

    # Panel (b): L=2 Rational Witness correlation & connected-covariance decay (log scale)
    Ns = list(range(0, 9))
    lam = 1089.0
    sr = 16.0 / 33.0
    c_sq = 36450.0 / 1073.0
    Z0 = 34.0
    K = np.array([
        [16 * 49, 4 * 28, 4 * 28, 16 * 16],
        [4 * 28, 49, 16, 4 * 28],
        [4 * 28, 16, 49, 4 * 28],
        [16 * 16, 4 * 28, 4 * 28, 16 * 49],
    ], dtype=float)
    s = np.array([4.0, 1.0, 1.0, 4.0])
    v = np.array([32.0, 7.0, 7.0, 32.0])
    A_odd = np.array([1.0, 1.0, -1.0, -1.0])
    A_even = np.array([1.0, 0.0, 0.0, 0.0])
    sAo = s * A_odd
    sAe = s * A_even
    mu_e = float(np.dot(v, sAe) / np.dot(v, s))
    sAe_til = sAe - mu_e * s

    corr_odd, bnd_odd_psd, bnd_odd_gen = [], [], []
    cov_ev, bnd_ev = [], []
    KN = np.eye(4)
    for N in Ns:
        ZN = float(s @ KN @ s)
        corr_odd.append(abs(float(sAo @ KN @ sAo) / ZN))
        bnd_odd_psd.append((float(np.dot(sAo, sAo)) / c_sq) * (sr ** N))
        bnd_odd_gen.append((2.0 * float(np.dot(sAo, sAo)) / c_sq) * (sr ** N))
        num_e = float(sAe @ KN @ sAe)
        e0 = float(sAe @ KN @ s)
        cov_ev.append(abs(num_e / ZN - (e0 / ZN) ** 2))
        bnd_ev.append((float(np.dot(sAe_til, sAe_til)) * Z0 / (c_sq ** 2)) * (sr ** N))
        KN = KN @ K

    ax2.semilogy(Ns, bnd_odd_gen, ":", color="#7f7f7f", lw=1.5, label=r"General bound $2\|sA\|^2 c^{-2}\rho^N$")
    ax2.semilogy(Ns, bnd_odd_psd, "--", color="#2e7d32", lw=1.8, label=r"PSD zero-threshold bound $\|sA\|^2 c^{-2}\rho^N$")
    ax2.semilogy(Ns, corr_odd, "o-", color="#1f4e79", lw=2.0, ms=5.0, label=r"Exact $|\mathbf{E}_N[\sigma_1(0)\sigma_1(N)]|$")
    ax2.semilogy(Ns, bnd_ev, "-.", color="#c55a11", lw=1.6, label=r"Connected bound $\|s\tilde{A}\|^2 Z_0 c^{-4}\rho^N$")
    ax2.semilogy(Ns, cov_ev, "D-", color="#b22222", lw=1.8, ms=4.5, label=r"Exact $|\mathrm{Cov}_N(\mathbf{1}_{++},\mathbf{1}_{++})|$")
    ax2.set_xlabel(r"Time separation $N$ ($L=2$ rational witness, $\rho = 16/33$)")
    ax2.set_ylabel(r"Correlation / upper bound (log scale)")
    ax2.set_title(r"(b) Zero-Threshold & Connected-Covariance Decay")
    ax2.set_xticks(Ns)
    ax2.legend(loc="lower left", fontsize=7.6, frameon=True, framealpha=0.92)

    fig.tight_layout()
    fig.savefig(fig_dir / "fig2_strong_coupling_and_decay.pdf", bbox_inches="tight")
    plt.close(fig)
    print("Generated both vector PDF figures cleanly.")


if __name__ == "__main__":
    main()

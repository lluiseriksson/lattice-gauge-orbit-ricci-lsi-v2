#!/usr/bin/env python3
"""Generate publication-grade vector PDF figures for ARR-2026-7709A2RGAP84Y9YZ v2."""
from __future__ import annotations

import json
import math
import pathlib
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

ROOT = pathlib.Path(__file__).resolve().parent.parent
FIG_DIR = ROOT / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 9.5,
    "axes.labelsize": 10,
    "axes.titlesize": 10.5,
    "legend.fontsize": 8.5,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "axes.grid": True,
    "grid.alpha": 0.28,
    "grid.linestyle": "--",
})


def make_fig1() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 3.9), constrained_layout=True)

    # Panel (a): Volume-independent tensorized LSI alpha_tens vs RCD(K,N) alpha_RCD(|E|) vs v1 baseline
    edges = np.arange(1, 17)
    colors = {2: "#1f5aa6", 3: "#c0392b", 4: "#1e8449"}
    for nc in (2, 3, 4):
        dG = nc * nc - 1
        N = edges * dG
        alpha_tens = (dG / (dG - 1.0)) * (nc / 4.0)
        alpha_rcd = (N / (N - 1.0)) * (nc / 4.0)
        k_inf = nc / 4.0
        ax1.axhline(alpha_tens, color=colors[nc], ls="-", lw=2.0,
                    label=rf"$\mathrm{{SU}}({nc})$: $\alpha_{{\mathrm{{tens}}}}={dG}/{dG-1}\cdot {nc}/4$")
        ax1.plot(edges, alpha_rcd, "o--", color=colors[nc], lw=1.3, ms=3.8, alpha=0.8)
        ax1.axhline(k_inf, color=colors[nc], ls=":", lw=1.1, alpha=0.65)

    ax1.plot([], [], "o--", color="#444444", lw=1.3, ms=3.8, label=r"$\alpha_{\mathrm{RCD}}(|E|)$ (direct $\mathrm{RCD}(K,N)$)")
    ax1.plot([], [], ":", color="#444444", lw=1.1, label=r"v1 baseline $N_c/4$")
    ax1.set_xlabel(r"Number of lattice bonds $|E|$")
    ax1.set_ylabel(r"Certified Haar LSI constant ($c=2$)")
    ax1.set_title(r"(a) Tensorized $\alpha_{\mathrm{tens}}$ vs.\ Direct $\alpha_{\mathrm{RCD}}(|E|)$")
    ax1.set_xlim(0.7, 16.3)
    ax1.set_ylim(0.45, 1.15)
    ax1.legend(loc="upper right", frameon=True, framealpha=0.92, fontsize=7.4)

    # Panel (b): Exact Weyl-alcove diameter vs Bonnet-Myers bound on (SU(N_c), g_2)
    ncs = np.arange(2, 13)
    half_prod = (ncs // 2) * ((ncs + 1) // 2)
    d_exact = np.sqrt(8.0 * half_prod / ncs)
    d_bm = np.sqrt(4.0 * (ncs * ncs - 2.0) / ncs)

    ax2.plot(ncs, d_bm, "s--", color="#7f8c8d", lw=1.7, ms=5,
             label=r"Bonnet--Myers $\mathrm{diam}_{\mathrm{BM}}/\pi = \sqrt{4(N_c^2-2)/N_c}$")
    ax2.plot(ncs, d_exact, "o-", color="#1f5aa6", lw=2.0, ms=5.5,
             label=r"Exact Weyl alcove $\mathrm{diam}(\mathrm{SU}(N_c), g_2)/\pi$")
    ax2.fill_between(ncs, d_exact, d_bm, color="#1f5aa6", alpha=0.10)
    ax2.annotate(r"Exact equality ($2\pi$) at $\mathrm{SU}(2)$",
                 xy=(2, 2.0), xytext=(3.6, 1.75),
                 arrowprops=dict(arrowstyle="->", color="#2c3e50", lw=1.0),
                 fontsize=8.3, color="#2c3e50")
    ax2.annotate(r"Ratio $\to 1/\sqrt{2}$",
                 xy=(11, 0.5 * (d_exact[-2] + d_bm[-2])), xytext=(7.2, 5.2),
                 arrowprops=dict(arrowstyle="->", color="#2c3e50", lw=1.0),
                 fontsize=8.3, color="#2c3e50")

    ax2.set_xlabel(r"Color rank $N_c$")
    ax2.set_ylabel(r"Diameter / $\pi$ (metric $g_2 = -2\,\mathrm{tr}$)")
    ax2.set_title(r"(b) Exact $\mathrm{SU}(N_c)$ Diameter vs. Bonnet--Myers")
    ax2.set_xticks(ncs)
    ax2.legend(loc="upper left", frameon=True, framealpha=0.92)

    fig.savefig(FIG_DIR / "fig1_ricci_lsi_diameter.pdf", format="pdf")
    plt.close(fig)


def make_fig2() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 3.9), constrained_layout=True)

    # Panel (a): Exact single-plaquette Wilson oscillation omega(N_c)
    ncs = np.arange(2, 12)
    omega = np.array([2.0 if n % 2 == 0 else 1.0 + math.cos(math.pi / n) for n in ncs])
    even_mask = (ncs % 2 == 0)
    odd_mask = ~even_mask

    ax1.axhline(2.0, color="#7f8c8d", ls="--", lw=1.2, label=r"Naive / even-$N_c$ bound $\omega = 2$")
    ax1.plot(ncs[even_mask], omega[even_mask], "s", color="#34495e", ms=6.5, label=r"Even $N_c$: exact $\omega(N_c) = 2$")
    ax1.plot(ncs[odd_mask], omega[odd_mask], "o-", color="#c0392b", lw=1.8, ms=7.0,
             label=r"Odd $N_c$: exact $\omega(N_c) = 1 + \cos(\pi/N_c)$")
    ax1.annotate(r"$\mathrm{SU}(3)$ exact SOS: $\omega(3) = 3/2$",
                 xy=(3, 1.5), xytext=(4.3, 1.54),
                 arrowprops=dict(arrowstyle="->", color="#c0392b", lw=1.1),
                 fontsize=8.6, color="#c0392b", fontweight="bold")
    ax1.set_xlabel(r"Color rank $N_c$")
    ax1.set_ylabel(r"Single-plaquette oscillation $\omega(N_c)$")
    ax1.set_title(r"(a) Exact Wilson Plaquette Oscillation $\omega(N_c)$")
    ax1.set_xticks(ncs)
    ax1.set_ylim(1.42, 2.08)
    ax1.legend(loc="lower right", frameon=True, framealpha=0.92)

    # Panel (b): Certified SU(3) Wilson LSI constant alpha(beta) on |P|=1, 2, 4
    betas = np.linspace(0.0, 2.5, 200)
    configs = [
        (r"$|\mathcal{P}|=1$ (single plaq., $|E|=4$)", 4, 1, "#1f5aa6"),
        (r"$|\mathcal{P}|=2$ (2-plaq. block, $|E|=6$)", 6, 2, "#1e8449"),
        (r"$|\mathcal{P}|=4$ ($2\times 2$ torus, $|E|=8$)", 8, 4, "#c0392b"),
    ]
    for lbl, nE, nP, col in configs:
        a_v2 = (8.0 / 7.0) * 0.75 * np.exp(-betas * 1.5 * nP)
        a_v1 = 0.75 * np.exp(-betas * 2.0 * nP)
        ax2.semilogy(betas, a_v2, "-", color=col, lw=2.0, label=f"v2 exact: {lbl}")
        ax2.semilogy(betas, a_v1, ":", color=col, lw=1.4, alpha=0.8)

    ax2.plot([], [], ":", color="#555555", lw=1.4, label=r"v1 baseline ($\omega=2, N=\infty$)")
    ax2.set_xlabel(r"Inverse coupling $\beta$")
    ax2.set_ylabel(r"Certified $\mathrm{SU}(3)$ LSI constant $\alpha(\beta)$ ($c=2$)")
    ax2.set_title(r"(b) $\mathrm{SU}(3)$ Wilson LSI: v2 Sharpening \& Volume Decay")
    ax2.set_xlim(0.0, 2.5)
    ax2.set_ylim(1e-9, 1.5)
    ax2.legend(loc="lower left", frameon=True, framealpha=0.92, fontsize=7.6)

    fig.savefig(FIG_DIR / "fig2_wilson_oscillation_lsi.pdf", format="pdf")
    plt.close(fig)


if __name__ == "__main__":
    make_fig1()
    make_fig2()
    print("Generated vector figures in", FIG_DIR)

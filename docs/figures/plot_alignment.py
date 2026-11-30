"""Draw the README bar plot from the released counterexample corpus."""
import argparse
from fractions import Fraction
import json
from pathlib import Path
from zipfile import ZipFile

import matplotlib.pyplot as plt


def counts(corpus):
    with ZipFile(corpus) as archive:
        manifest = json.loads(archive.read("manifest.json"))
        heating = manifest["heating"]
        fits = json.loads(archive.read(heating["measurements"]), parse_float=Fraction)["fits"]
        cases = json.loads(archive.read(heating["programs"]))
    sky = manifest["sky"]
    rows = []
    for expected, verdict in [("misaligned", "lean_rejected"), ("aligned", "proved")]:
        subset = [row for row in sky if row["expected"] == expected]
        rows.extend((sum(row["verdicts"][version] == verdict for row in subset), len(subset))
                    for version in ("original", "current"))

    def slope(weights):
        terms = [(wa * wb, a["delayUs"] - b["delayUs"], a["occupation"] - b["occupation"])
                 for a, wa in zip(fits, weights, strict=True) for b, wb in zip(fits, weights, strict=True)]
        return sum(w * dx * dy for w, dx, dy in terms) / sum(w * dx**2 for w, dx, _ in terms)

    target = slope([1] * len(fits))
    faults = [case["weights"] for case in cases if case["expected"] == "misaligned"]
    rate_rejects = [slope(ws) != target for ws in faults]
    rows.extend([(sum(rate_rejects), len(faults)),
                 (sum(rejected or len(set(ws)) != 1 for ws, rejected in zip(faults, rate_rejects, strict=True)), len(faults))])
    return rows


def draw(rows, output):
    fig, ax = plt.subplots(figsize=(9.2, 4.85))
    fig.subplots_adjust(left=.25, right=.81, top=.96, bottom=.15)
    ys = [6.6, 5.9, 4.1, 3.4, 1.6, .9]
    names = ["Original proof", "Revised proof", "Original proof", "Revised proof",
             "Rate only", "Rate and method"]
    colors = ["#64748b", "#007768"] * 3
    for y, label, color, (correct, total) in zip(ys, names, colors, rows, strict=True):
        pct = correct / total * 100
        ax.barh(y, pct, height=.47, color=color, zorder=3)
        if correct == 0:
            ax.scatter(0, y, marker="o", s=28, facecolors="white", edgecolors=color, zorder=4, clip_on=False)
        ax.text(-.035, y, label, transform=ax.get_yaxis_transform(), ha="right", va="center",
                fontsize=10, color="#364453")
        ax.text(1.03, y, f"{correct}/{total}  ({pct:.0f}%)", transform=ax.get_yaxis_transform(),
                va="center", fontsize=10, color="#172b34")
    for y, title in zip([7.45, 4.95, 2.45],
                        ["Sky · Faulty programs rejected", "Sky · Valid controls accepted",
                         "Ion heating · Unequal-weight methods rejected"], strict=True):
        ax.text(-.385, y, title, transform=ax.get_yaxis_transform(), va="center",
                fontsize=12.5, weight="bold", color="#142f35")
    ax.set(xlim=(0,100), ylim=(.3,7.9), yticks=[], xticks=[0,25,50,75,100])
    ax.set_xticklabels(["0%", "25%", "50%", "75%", "100%"])
    ax.set_xlabel("Share of programs with the expected verdict", fontsize=10, labelpad=9)
    ax.tick_params(axis="x", length=0, colors="#475569", labelsize=9)
    ax.set_axisbelow(True)
    ax.grid(axis="x", color="#dce4e6", linewidth=.8)
    for spine in ax.spines.values():
        spine.set_visible(False)
    fig.savefig(output, dpi=170, facecolor="white", bbox_inches="tight", pad_inches=.2)
    plt.close(fig)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("corpus", type=Path)
    parser.add_argument("--out", type=Path, default=Path(__file__).with_name("alignment-results.png"))
    args = parser.parse_args()
    draw(counts(args.corpus), args.out)

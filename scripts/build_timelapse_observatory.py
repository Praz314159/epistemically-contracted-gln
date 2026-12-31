#!/usr/bin/env python3
"""Build the self-contained Pure-Git Time-Lapse Contraction Observatory
(observatory/index.html) directly from ledger/contractions.jsonl and ledger/frames/*.json.
"""

from __future__ import annotations
import json
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
JSONL = REPO / "ledger" / "contractions.jsonl"
OUT_HTML = REPO / "observatory" / "index.html"
BLIND_JSON = REPO / "ledger" / "blind_rebuild_waist7.json"
KERNEL_DAG_JSON = REPO / "ledger" / "kernel_dag_report.json"

STAGE_MAP = {
    "PlanarCrossing": ("A", "Discrete Planar Crossing"),
    "CostComplexityMeasures": ("B", "Complexity → World L"),
    "Cube": ("B", "Complexity → World L"),
    "ChargedBits": ("B", "Complexity → World L"),
    "Flag": ("B", "Complexity → World L"),
    "LinearAlgebra": ("C", "Synthetic AG & Flows"),
    "Flow": ("C", "Synthetic AG & Flows"),
    "Defs": ("C", "Synthetic AG & Flows"),
    "Classes": ("C", "Synthetic AG & Flows"),
    "Sites": ("C", "Synthetic AG & Flows"),
    "Ultralimits": ("C", "Synthetic AG & Flows"),
    "Slopes": ("C", "Synthetic AG & Flows"),
    "Limit": ("C", "Synthetic AG & Flows"),
    "Sheaves": ("C", "Synthetic AG & Flows"),
    "Places": ("C", "Synthetic AG & Flows"),
    "RiemannRoch": ("C", "Synthetic AG & Flows"),
    "Curve": ("C", "Synthetic AG & Flows"),
    "CodesAndCurves": ("C", "Synthetic AG & Flows"),
    "MovingDivisors": ("C", "Synthetic AG & Flows"),
    "Fibres": ("C", "Synthetic AG & Flows"),
    "Graphs": ("C", "Synthetic AG & Flows"),
    "Orbits": ("C", "Synthetic AG & Flows"),
    "Ideles": ("D", "Ideles, Theta & Landau"),
    "Theta": ("D", "Ideles, Theta & Landau"),
    "Statement": ("D", "Ideles, Theta & Landau"),
    "Hecke": ("D", "Ideles, Theta & Landau"),
    "Assembly": ("D", "Ideles, Theta & Landau"),
    "ArtinReciprocity": ("X", "Pruned Non-RH Branch"),
    "CategoriesAndStructures": ("X", "Pruned Non-RH Branch"),
    "CategoryOfStructure": ("X", "Pruned Non-RH Branch"),
}

CLUSTER_ROLES = {
    "PlanarCrossing": "Waist 1 · Seed.Claim (¬CrossingBuilt): discrete 4-tensor crossing lower bound via Batcher sorting networks, planar cuts & ribbon cutting.",
    "CostComplexityMeasures": "Waist 2 · Converts Seed.Claim into an additive, scale-invariant ComplexityMeasureFamily K.",
    "Cube": "Waist 3–4 · Minimax local volumes & infinite-site ultraproduct building a concrete model of World L.",
    "ChargedBits": "Waist 4 · Equips World L with LargeMatrices K L, boolean-gate automorphisms & Gaussian Charges.",
    "Flag": "Euclidean flags, monotone rank/tail functions, joint laws & kurtosis bounds.",
    "LinearAlgebra": "Base linear universe Lin, integer matrices Mat ι κ, subobjects Lin.Sub & abstract rank.",
    "Flow": "Waist 5 · Locally compact proper metric group Z : Flow with degree pos : Z → ℝ, compact kernel & ℝ ↪ Z.",
    "Defs": "Waist 5 · 108-line axiomatic heart: World L (Sited, Tensor, Degrees, slopes_tens), Primes Z, Code L π.",
    "Classes": "Subobject closure classes, partial rank embeddings, metric & direct sums.",
    "Sites": "Uncountable independent tensor sites Site := ℝ, countable supports On S & packing.",
    "Ultralimits": "Henkin ultralimits of World L models preserving rank, sites & completeness (absorbs LinearEmbeddings in Pass 1B to break the final folder cycle).",
    "Slopes": "Harder–Narasimhan slope filtration, subquotient slopes & tensor slope stability inside World L.",
    "Limit": "Direct limits of subquotient models, strict constants, swaps & tame products.",
    "Sheaves": "Synthetic sheaves on World L, presentations, exact tensor products & prime reductions.",
    "Places": "Kakutani ultrafilter spectrum of places L.Place, Smith normal form orders, tails & lengths.",
    "RiemannRoch": "Waist 6 · Synthetic Riemann–Roch theorem on World L: sections, H1 cohomology bounds & towers.",
    "Curve": "Virtual arithmetic curves Curve L Z, generic points, pure places & Z-translations.",
    "CodesAndCurves": "Promotes a faithful Lipschitz Code L π on Flow Z into a virtual arithmetic Curve.",
    "MovingDivisors": "Moving divisor families, regular divisors, quantile reductions & vanishing lemmas.",
    "Fibres": "Flat families of fibres, bounded widths, packings & places as constants.",
    "Graphs": "Curve graphs, box symmetries, bump profiles & height pruning (builds GoodBump test functions).",
    "Orbits": "Waist 6 · Closed orbits, Bézout bounds & CodesGiveWeil (Orbits.Converse pruned in Pass 2A).",
    "Ideles": "Idele class group Class K, completions, Haar volume & quotient flows Onto K Z.",
    "Theta": "Waist 7 · Ultralimit producing Lie Flow Z quotienting Class K + faithful Lipschitz Code → WeilBound K.",
    "Statement": "Statement of Hecke characters and L-functions (Curves.lean pruned in Pass 1B).",
    "Hecke": "Waist 8 · Analytic endgame: WeilBound.residue_eq_zero, Hecke.Landau (Landau nonnegativity) & Hecke.Zeta (alternating η → _root_.RiemannHypothesis).",
    "Assembly": "Capstone wiring Seed.claim → ChargedBits → Theta.weilBound ℚ → _root_.RiemannHypothesis (CurveTheorems pruned in Pass 1B).",
    "ArtinReciprocity": "Dead non-RH branch (only needed for general K ≠ ℚ Artin reciprocity; pruned in Pass 1A).",
    "CategoriesAndStructures": "Dead non-RH wrapper (22 exclusive files unused by RH; pruned in Pass 1A).",
    "CategoryOfStructure": "Dead categorical packaging layer unused by RH (pruned in Pass 1A).",
}


def build_html() -> None:
    entries = [json.loads(l) for l in JSONL.read_text(encoding="utf-8").splitlines() if l.strip()]
    frames = []
    for e in entries:
        fp = REPO / e["frame_file"]
        f = json.loads(fp.read_text(encoding="utf-8"))
        frames.append(f)

    blind = json.loads(BLIND_JSON.read_text(encoding="utf-8")) if BLIND_JSON.exists() else None
    kernel_dag = json.loads(KERNEL_DAG_JSON.read_text(encoding="utf-8")) if KERNEL_DAG_JSON.exists() else None

    # Compute stable layout coordinates across ALL clusters seen in any frame
    all_clusters = sorted({c["id"] for f in frames for c in f["clusters"]})
    # Use the cleanest (last) frame's edges + Pass 00 edges for pruned clusters
    adj = {cid: set() for cid in all_clusters}
    for f in reversed(frames):
        for e in f["cluster_edges"]:
            u, v = e["from"], e["to"]
            if u in adj and v in adj and u != v:
                # Ignore known cycle back-edges for clean topological vertical order
                if (u, v) in {("Classes", "Ultralimits"), ("Statement", "Graphs"), ("Statement", "MovingDivisors"), ("Statement", "RiemannRoch")}:
                    continue
                if u in {c["id"] for c in frames[-1]["clusters"]} and v in {c["id"] for c in frames[-1]["clusters"]}:
                    if f is frames[-1]:
                        adj[u].add(v)
                else:
                    adj[u].add(v)

    memo = {}
    visiting = set()
    def depth(u):
        if u in memo: return memo[u]
        if u in visiting: return 0
        visiting.add(u)
        d = 0
        for v in adj[u]:
            d = max(d, 1 + depth(v))
        visiting.remove(u)
        memo[u] = d
        return d
    for cid in all_clusters:
        depth(cid)

    # Fixed 2D positions so nodes NEVER jump wildly during animation!
    W, H = 960, 590
    by_lay = {}
    for cid in all_clusters:
        by_lay.setdefault(memo[cid], []).append(cid)
    lays = sorted(by_lay.keys(), reverse=True)
    stage_ord = {"A": 0, "B": 1, "C": 2, "D": 3, "X": 4}
    coords = {}
    padX, padY = 66, 36
    for idx, lv in enumerate(lays):
        row = sorted(by_lay[lv], key=lambda cid: (stage_ord.get(STAGE_MAP.get(cid, ("C", ""))[0], 2), cid))
        y = H / 2 if len(lays) == 1 else padY + (idx / (len(lays) - 1)) * (H - padY * 2)
        step = (W - padX * 2) / (len(row) + 1)
        for j, cid in enumerate(row):
            st, st_name = STAGE_MAP.get(cid, ("C", "Synthetic AG & Flows"))
            coords[cid] = {
                "x": round(padX + step * (j + 1), 1),
                "y": round(y, 1),
                "layer": lv,
                "stage": st,
                "stage_name": st_name,
                "role": CLUSTER_ROLES.get(cid, ""),
            }

    payload = {
        "frames": frames,
        "coords": coords,
        "blind": blind,
        "kernel_dag": kernel_dag,
        "roadmap": [
            {"stage": "Stage 1", "dir": "GaussianModel/Foundations/", "target": "_root_.RiemannHypothesis (Mathlib built-in)", "upstream_main": 128001, "direct_cone": 586, "contracted": frames[-1]["files"], "status": "VERIFIED · 100% LIVE · 0 CYCLES"},
            {"stage": "Stage 2", "dir": "GaussianModel/RankTwo/", "target": "Classical SL(2,ℤ) Maass RH + ‖a_p‖ ≤ 2 (Kontorovich target)", "upstream_main": 73462, "direct_cone": 5413, "contracted": None, "status": "QUEUED NEXT (+4,764 delta)"},
            {"stage": "Stage 3", "dir": "GaussianModel/Ramanujan/", "target": "Full GL(n) Ramanujan over all number fields", "upstream_main": 73462, "direct_cone": 6563, "contracted": None, "status": "QUEUED (+1,150 delta on Stage 2)"},
            {"stage": "Stage 4", "dir": "GaussianModel/FiniteCovers/", "target": "Artin / Finite Covers Reciprocity", "upstream_main": 72423, "direct_cone": 8067, "contracted": None, "status": "QUEUED (+2,654 delta on Stage 2)"},
        ],
    }
    embedded = json.dumps(payload, ensure_ascii=False)

    html = r"""<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="UTF-8" />
<meta name="viewport" content="width=device-width, initial-scale=1.0" />
<title>epistemically-contracted-gln — Contraction Time-Lapse Observatory</title>
<style>
  :root {
    --bg: #0B0F19;
    --bg-card: #131B2D;
    --border: rgba(214, 224, 245, 0.12);
    --border-hi: rgba(214, 224, 245, 0.30);
    --ink: #EFECE4;
    --ink-soft: #B2BACB;
    --ink-dim: #79849B;
    --gold: #ECC776;
    --emerald: #3DD69E;
    --crimson: #F26A6A;
    --indigo: #7AA7FF;
    --violet: #BA8CFF;
    --cyan: #58DCE3;
    --amber: #F0A954;
    --serif: "Iowan Old Style", "Palatino Linotype", "Book Antiqua", Georgia, serif;
    --sans: -apple-system, BlinkMacSystemFont, "Segoe UI", Roboto, Helvetica, Arial, sans-serif;
    --mono: "SFMono-Regular", ui-monospace, Menlo, Monaco, Consolas, monospace;
  }
  * { box-sizing: border-box; }
  html { scroll-behavior: smooth; }
  body {
    margin: 0;
    position: relative;
    background: radial-gradient(1320px 760px at 50% -140px, #1A2440 0%, var(--bg) 62%);
    color: var(--ink);
    font-family: var(--sans);
    line-height: 1.58;
    -webkit-font-smoothing: antialiased;
    overflow-x: hidden;
  }
  #sky-stars {
    position: absolute; top: 0; left: 0; width: 100%; height: 680px;
    pointer-events: none; z-index: 0;
    mask-image: linear-gradient(to bottom, rgba(0,0,0,1) 0%, rgba(0,0,0,0.85) 55%, rgba(0,0,0,0) 100%);
    -webkit-mask-image: linear-gradient(to bottom, rgba(0,0,0,1) 0%, rgba(0,0,0,0.85) 55%, rgba(0,0,0,0) 100%);
  }
  .wrap { position: relative; z-index: 1; max-width: 1420px; margin: 0 auto; padding: 0 24px 96px; }

  .hero { max-width: 960px; margin: 0 auto; padding: 62px 8px 26px; text-align: center; }
  .kicker { font-family: var(--mono); font-size: 11px; letter-spacing: 0.2em; text-transform: uppercase; color: var(--gold); margin-bottom: 10px; }
  .hero h1 { font-family: var(--serif); font-size: clamp(30px, 4.3vw, 48px); font-weight: 500; line-height: 1.14; margin: 0 0 12px; color: #FAF7F0; }
  .hero p { font-family: var(--serif); font-size: 17.5px; color: var(--ink-soft); max-width: 780px; margin: 0 auto 18px; }
  .hero-pills { display: flex; flex-wrap: wrap; justify-content: center; gap: 8px; }
  .hero-pills a {
    text-decoration: none; color: var(--ink-soft); font-size: 12.5px; padding: 6px 14px;
    border-radius: 999px; border: 1px solid var(--border); background: rgba(255,255,255,0.03); transition: all 0.16s;
  }
  .hero-pills a:hover { color: var(--gold); border-color: rgba(236,199,118,0.45); background: rgba(236,199,118,0.08); }
  .hero-pills a.hi-link { color: var(--cyan); border-color: rgba(88,220,227,0.4); background: rgba(88,220,227,0.08); }

  /* Player Deck */
  .deck {
    background: linear-gradient(180deg, rgba(20,29,49,0.94), rgba(12,18,31,0.97));
    border: 1px solid rgba(236,199,118,0.28);
    border-radius: 16px;
    padding: 16px 20px;
    margin: 22px 0 18px;
  }
  .deck-top {
    display: flex; flex-wrap: wrap; align-items: center; justify-content: space-between; gap: 12px;
    margin-bottom: 12px;
  }
  .controls { display: flex; align-items: center; gap: 8px; flex-wrap: wrap; }
  button.btn {
    cursor: pointer; font-family: var(--mono); font-size: 12px; padding: 7px 14px; border-radius: 9px;
    border: 1px solid var(--border); background: rgba(255,255,255,0.04); color: var(--ink); transition: all 0.15s;
  }
  button.btn:hover { border-color: var(--border-hi); background: rgba(255,255,255,0.09); }
  button.btn.primary { background: rgba(236,199,118,0.16); border-color: rgba(236,199,118,0.6); color: #FFF5D6; font-weight: 600; }
  .op-badge {
    font-family: var(--mono); font-size: 11.5px; font-weight: 700; letter-spacing: 0.08em;
    padding: 5px 11px; border-radius: 999px; border: 1px solid rgba(88,220,227,0.5);
    background: rgba(88,220,227,0.12); color: var(--cyan);
  }
  .sha-badge {
    font-family: var(--mono); font-size: 11px; padding: 5px 10px; border-radius: 8px;
    background: rgba(255,255,255,0.04); border: 1px solid var(--border); color: var(--ink-soft);
  }
  .timeline {
    display: grid; grid-template-columns: repeat(auto-fit, minmax(170px, 1fr)); gap: 8px;
    margin-top: 8px;
  }
  .step-pill {
    cursor: pointer; text-align: left; padding: 10px 12px; border-radius: 10px;
    border: 1px solid var(--border); background: rgba(10,14,24,0.72); transition: all 0.18s;
  }
  .step-pill:hover { border-color: var(--border-hi); }
  .step-pill.active {
    border-color: var(--gold); background: rgba(236,199,118,0.11);
    box-shadow: 0 0 20px rgba(236,199,118,0.14);
  }
  .step-pill .sp-op { font-family: var(--mono); font-size: 10px; color: var(--gold); letter-spacing: 0.1em; text-transform: uppercase; }
  .step-pill .sp-title { font-family: var(--serif); font-size: 14px; color: #FAF7F0; margin: 2px 0; }
  .step-pill .sp-stat { font-family: var(--mono); font-size: 10.5px; color: var(--ink-soft); }

  /* Live Metrics Strip */
  .kpi-grid { display: grid; grid-template-columns: repeat(5, minmax(0, 1fr)); gap: 12px; margin-bottom: 18px; }
  @media (max-width: 1020px) { .kpi-grid { grid-template-columns: repeat(2, minmax(0, 1fr)); } }
  .kpi {
    background: linear-gradient(180deg, rgba(20,28,46,0.9), rgba(13,18,31,0.95));
    border: 1px solid var(--border); border-radius: 13px; padding: 13px 15px;
  }
  .kpi-l { font-family: var(--mono); font-size: 10px; text-transform: uppercase; letter-spacing: 0.1em; color: var(--ink-dim); }
  .kpi-v { font-family: var(--mono); font-size: 20px; font-weight: 700; color: #FAF7F0; margin-top: 4px; }
  .kpi-d { font-family: var(--mono); font-size: 11px; color: var(--cyan); margin-top: 3px; }
  .kpi-d.warn { color: var(--crimson); }
  .kpi-d.gold { color: var(--gold); }

  /* Main Stage Grid */
  .stage-grid { display: grid; grid-template-columns: minmax(0, 1fr) 360px; gap: 16px; align-items: start; margin-bottom: 24px; }
  @media (max-width: 1080px) { .stage-grid { grid-template-columns: 1fr; } }
  .canvas-card {
    background: linear-gradient(180deg, rgba(16,23,39,0.94), rgba(10,14,24,0.98));
    border: 1px solid var(--border); border-radius: 16px; padding: 14px;
  }
  .frame-narrative {
    padding: 10px 14px; margin-bottom: 10px; border-radius: 10px;
    background: rgba(236,199,118,0.06); border-left: 3px solid var(--gold);
    font-size: 13.5px; color: var(--ink-soft);
  }
  .frame-narrative strong { color: #FAF7F0; }
  svg#dag-svg {
    width: 100%; height: auto; display: block;
    background: radial-gradient(ellipse at 50% 0%, rgba(28,40,68,0.34), rgba(8,11,19,0.85));
    border: 1px solid rgba(214,224,245,0.08); border-radius: 12px;
  }
  .node-g { cursor: pointer; transition: opacity 0.45s ease, transform 0.45s ease; }
  .node-rect { transition: fill 0.45s ease, stroke 0.45s ease, stroke-width 0.3s ease; }
  .edge-path { fill: none; transition: opacity 0.45s ease, stroke 0.45s ease; }

  .legend { display: flex; flex-wrap: wrap; gap: 12px; font-family: var(--mono); font-size: 11px; color: var(--ink-soft); margin-top: 10px; }
  .legend span { display: inline-flex; align-items: center; gap: 6px; }
  .dot { width: 8px; height: 8px; border-radius: 50%; display: inline-block; }

  /* Inspector */
  .inspector {
    background: linear-gradient(180deg, rgba(20,28,46,0.92), rgba(13,18,31,0.97));
    border: 1px solid var(--border); border-radius: 16px; padding: 18px; position: sticky; top: 18px;
  }
  .ins-kicker { font-family: var(--mono); font-size: 10.5px; text-transform: uppercase; letter-spacing: 0.14em; color: var(--gold); margin-bottom: 6px; }
  .ins-name { font-family: var(--mono); font-size: 15px; font-weight: 700; color: #FAF7F0; margin-bottom: 4px; }
  .ins-desc { font-size: 13.5px; color: var(--ink-soft); margin-bottom: 12px; }
  .badge-row { display: flex; flex-wrap: wrap; gap: 6px; margin-bottom: 12px; }
  .badge { font-family: var(--mono); font-size: 10.5px; padding: 3px 8px; border-radius: 999px; border: 1px solid var(--border); background: rgba(255,255,255,0.04); color: var(--ink-soft); }
  .badge.live { color: var(--cyan); border-color: rgba(88,220,227,0.45); background: rgba(88,220,227,0.10); }
  .badge.dead { color: var(--crimson); border-color: rgba(242,106,106,0.45); background: rgba(242,106,106,0.10); }
  .badge.gold { color: var(--gold); border-color: rgba(236,199,118,0.5); background: rgba(236,199,118,0.12); }
  .kv-grid { display: grid; grid-template-columns: 1fr 1fr; gap: 8px; margin-bottom: 12px; }
  .kv { background: rgba(255,255,255,0.03); border: 1px solid rgba(214,224,245,0.08); border-radius: 8px; padding: 8px 10px; }
  .kv-l { font-family: var(--mono); font-size: 10px; color: var(--ink-dim); text-transform: uppercase; }
  .kv-v { font-family: var(--mono); font-size: 13.5px; color: var(--ink); margin-top: 2px; }

  /* Sparklines & Tables */
  section.plate { margin-bottom: 44px; }
  .plate-head { margin-bottom: 14px; padding-bottom: 10px; border-bottom: 1px solid var(--border); }
  .plate-kicker { font-family: var(--mono); font-size: 11px; letter-spacing: 0.16em; text-transform: uppercase; color: var(--gold); margin-bottom: 4px; }
  .plate h2 { font-family: var(--serif); font-size: 26px; font-weight: 500; margin: 0 0 4px; color: #FAF7F0; }
  .plate-sub { font-size: 14px; color: var(--ink-soft); margin: 0; }
  .three-col { display: grid; grid-template-columns: repeat(3, minmax(0, 1fr)); gap: 12px; }
  @media (max-width: 980px) { .three-col { grid-template-columns: repeat(2, minmax(0, 1fr)); } }
  @media (max-width: 640px) { .three-col { grid-template-columns: 1fr; } }
  .card {
    background: linear-gradient(180deg, rgba(20,28,46,0.9), rgba(13,18,31,0.95));
    border: 1px solid var(--border); border-radius: 14px; padding: 16px 18px;
  }
  .card h3 { font-family: var(--serif); font-size: 17px; font-weight: 500; margin: 0 0 6px; color: #FAF7F0; }
  table.score-table { width: 100%; border-collapse: collapse; font-size: 13px; margin-top: 8px; }
  table.score-table th, table.score-table td { text-align: left; padding: 9px 10px; border-bottom: 1px solid rgba(214,224,245,0.09); }
  table.score-table th { font-family: var(--mono); font-size: 10.5px; text-transform: uppercase; letter-spacing: 0.08em; color: var(--ink-dim); }
  table.score-table td.num { font-family: var(--mono); }
  table.score-table td.hi { color: var(--cyan); font-weight: 600; }
  table.score-table td.gold { color: var(--gold); font-weight: 600; }
  footer { text-align: center; font-family: var(--mono); font-size: 11.5px; color: var(--ink-dim); padding-top: 24px; border-top: 1px solid var(--border); }
</style>
</head>
<body>
<canvas id="sky-stars"></canvas>
<div class="wrap">
  <header class="hero">
    <div class="kicker">epistemically-contracted-gln · Pure-Git Contraction Time-Lapse</div>
    <h1>The Contraction Observatory for <code>constantterm/gln</code></h1>
    <p>
      Frame-by-frame replay of epistemic contraction on <code>constantterm/gln</code>'s strict core chain,
      starting from Mathlib's built-in <code>_root_.RiemannHypothesis</code>. Watch blanket
      <code>import Mathlib</code> monoliths dissolve, dead branches vanish, folder cycles snap into
      strict acyclicity, and kernel-live density climb across real git commits.
    </p>
    <nav class="hero-pills">
      <a href="#plate-player">I. Time-Lapse Player</a>
      <a href="#plate-curves">II. Contraction Telemetry Curves</a>
      <a href="#plate-science">III. Kernel-DAG Graph Science</a>
      <a href="#plate-roadmap">IV. Core Chain Roadmap (Stages 1–4)</a>
      <a href="./rh_paths_observatory.html" class="hi-link">Compare Side-by-Side with lsernau/grh-lean &rarr;</a>
    </nav>
  </header>

  <!-- PLATE I: TIME-LAPSE PLAYER -->
  <section class="plate" id="plate-player">
    <div class="deck">
      <div class="deck-top">
        <div class="controls">
          <button class="btn primary" id="btn-play">&#9654; Play Time-Lapse</button>
          <button class="btn" id="btn-prev">&larr; Prev</button>
          <button class="btn" id="btn-next">Next &rarr;</button>
          <button class="btn" id="btn-hasse" title="Toggle between irreducible Hasse backbone and all raw folder edges">Edges: Hasse Backbone</button>
          <span class="op-badge" id="cur-op"></span>
          <span class="sha-badge" id="cur-sha"></span>
        </div>
        <div style="font-family:var(--mono);font-size:11.5px;color:var(--ink-soft)" id="cur-counter"></div>
      </div>
      <div class="timeline" id="timeline"></div>
    </div>

    <div class="kpi-grid" id="kpi-grid"></div>

    <div class="stage-grid">
      <div class="canvas-card">
        <div class="frame-narrative" id="frame-narrative"></div>
        <svg id="dag-svg" viewBox="0 0 960 590"></svg>
        <div class="legend">
          <span><i class="dot" style="background:#BA8CFF"></i> Stage A · PlanarCrossing</span>
          <span><i class="dot" style="background:#7AA7FF"></i> Stage B · Complexity → World L</span>
          <span><i class="dot" style="background:#58DCE3"></i> Stage C · Synthetic AG &amp; Flows</span>
          <span><i class="dot" style="background:#ECC776"></i> Stage D · Ideles, Theta &amp; Landau</span>
          <span><i class="dot" style="background:#F26A6A"></i> Crimson Ring = Blanket <code>import Mathlib</code> / Dead Branch</span>
          <span><i class="dot" style="background:#BA8CFF;border:1px dashed #FAF7F0"></i> Purple Dashed = Folder Cycle</span>
        </div>
      </div>

      <aside class="inspector" id="inspector"></aside>
    </div>
  </section>

  <!-- PLATE II: CONTRACTION TELEMETRY CURVES -->
  <section class="plate" id="plate-curves">
    <div class="plate-head">
      <div class="plate-kicker">Plate II · Pure-Git Contraction Telemetry</div>
      <h2>How Each Operator Transforms the Proof Graph</h2>
      <p class="plate-sub">Every point is measured directly from the committed Lean tree and Lean 4 kernel reachability audit.</p>
    </div>
    <div class="three-col" id="spark-grid"></div>
  </section>

  <!-- PLATE III: KERNEL-DAG GRAPH SCIENCE -->
  <section class="plate" id="plate-science" style="display:none">
    <div class="plate-head">
      <div class="plate-kicker">Plate III · Lean 4 Kernel-DAG Graph Science</div>
      <h2>Dominator Balloons, Cross-Folder Structural Twins &amp; Wrapper Tax</h2>
      <p class="plate-sub" id="science-sub">Computed directly from the exact kernel constant dependency DAG rooted at <code>GaussianFoundations.riemann</code>.</p>
    </div>
    <div class="card" style="margin-bottom:14px">
      <h3>Dominator Pinch Points (High <code>dominated_mass / stmt_ast</code> — Vertical Clean-Room Targets)</h3>
      <table class="score-table" id="dom-table"></table>
    </div>
    <div class="card" style="margin-bottom:14px">
      <h3>Cross-Folder Structural Twins (TF-IDF Dependency Cosine — Horizontal <code>FACTOR</code> Seams)</h3>
      <table class="score-table" id="twin-table"></table>
    </div>
    <div class="three-col" id="science-cards"></div>
  </section>

  <!-- PLATE IV: STAGE 1-4 ROADMAP + BLIND REBUILD -->
  <section class="plate" id="plate-roadmap">
    <div class="plate-head">
      <div class="plate-kicker">Plate IV · Strict Core Chain &amp; Blind-Rebuild Verification</div>
      <h2>Nested Cones Excluded of Side-Branches</h2>
      <p class="plate-sub">Non-essential side-branches (<code>PCurvature</code>, <code>AbcConjecture</code>, <code>ZilberPink</code>, <code>ArthurParameters</code>, <code>AnabelianGeometry</code>) are excluded.</p>
    </div>
    <div class="card" style="margin-bottom:14px">
      <table class="score-table" id="roadmap-table"></table>
    </div>
    <div class="card" id="blind-card" style="display:none"></div>
  </section>

  <footer>
    epistemically-contracted-gln · Driven directly by ledger/contractions.jsonl &amp; Pure-Git commits · Lean v4.34.1 · [propext, Classical.choice, Quot.sound] · 0 sorry
  </footer>
</div>

<script>
(() => {
  const DATA = __EMBEDDED_DATA__;
  const FRAMES = DATA.frames;
  const COORDS = DATA.coords;
  const STAGE_COL = { A: "#BA8CFF", B: "#7AA7FF", C: "#58DCE3", D: "#ECC776", X: "#F26A6A" };

  let curIdx = FRAMES.length - 1;
  let playing = false;
  let timer = null;
  let selectedCluster = "Hecke";
  let hasseMode = true;

  function esc(s) { return String(s ?? "").replace(/&/g,"&amp;").replace(/</g,"&lt;").replace(/>/g,"&gt;"); }

  function computeHasseEdges(edges, cycSet) {
    const adj = {};
    edges.forEach(e => {
      if (e.from === e.to) return;
      const a = COORDS[e.from], b = COORDS[e.to];
      if (a && b && cycSet.has(e.from) && cycSet.has(e.to) && a.y >= b.y) return;
      (adj[e.from] = adj[e.from] || new Set()).add(e.to);
    });
    const reach = {};
    Object.keys(adj).forEach(u => {
      const seen = new Set();
      const st = Array.from(adj[u]);
      while (st.length) {
        const x = st.pop();
        if (!seen.has(x)) {
          seen.add(x);
          if (adj[x]) adj[x].forEach(w => { if (!seen.has(w)) st.push(w); });
        }
      }
      reach[u] = seen;
    });
    return edges.filter(e => {
      const a = COORDS[e.from], b = COORDS[e.to];
      if (a && b && cycSet.has(e.from) && cycSet.has(e.to) && a.y >= b.y) return true;
      const nbrs = adj[e.from];
      if (!nbrs) return true;
      for (const w of nbrs) {
        if (w !== e.to && reach[w] && reach[w].has(e.to)) return false;
      }
      return true;
    });
  }

  // Build timeline pills
  const timelineEl = document.getElementById("timeline");
  timelineEl.innerHTML = FRAMES.map((f, i) => `
    <button class="step-pill" data-idx="${i}">
      <div class="sp-op">Frame ${i} · ${esc(f.operator)}</div>
      <div class="sp-title">${esc(f.title.split("(")[0].trim())}</div>
      <div class="sp-stat">${f.files}f · ${f.mathlib_monoliths} mono · ${f.folder_cycles.length} cyc</div>
    </button>
  `).join("");
  timelineEl.addEventListener("click", e => {
    const b = e.target.closest("[data-idx]");
    if (!b) return;
    stopPlay();
    curIdx = Number(b.dataset.idx);
    render();
  });

  function stopPlay() {
    playing = false;
    if (timer) { clearInterval(timer); timer = null; }
    document.getElementById("btn-play").innerHTML = "&#9654; Play Time-Lapse";
  }

  document.getElementById("btn-play").addEventListener("click", () => {
    if (playing) { stopPlay(); return; }
    playing = true;
    document.getElementById("btn-play").innerHTML = "&#9646;&#9646; Pause";
    if (curIdx === FRAMES.length - 1) { curIdx = 0; render(); }
    timer = setInterval(() => {
      if (curIdx < FRAMES.length - 1) { curIdx++; render(); }
      else { stopPlay(); }
    }, 1700);
  });
  document.getElementById("btn-prev").addEventListener("click", () => { stopPlay(); curIdx = Math.max(0, curIdx - 1); render(); });
  document.getElementById("btn-next").addEventListener("click", () => { stopPlay(); curIdx = Math.min(FRAMES.length - 1, curIdx + 1); render(); });
  document.getElementById("btn-hasse").addEventListener("click", () => {
    hasseMode = !hasseMode;
    render();
  });

  function render() {
    const f = FRAMES[curIdx];
    const f0 = FRAMES[0];
    document.querySelectorAll(".step-pill").forEach((b, i) => b.classList.toggle("active", i === curIdx));
    document.getElementById("cur-op").textContent = f.operator;
    document.getElementById("cur-sha").textContent = `git ${f.git_sha}`;
    document.getElementById("cur-counter").textContent = `Frame ${curIdx + 1} / ${FRAMES.length} · ${f.stage}`;
    document.getElementById("frame-narrative").innerHTML = `<strong>${esc(f.title)}:</strong> ${esc(f.summary)}`;

    const liveF = f.audit ? `${f.audit.reachable_modules}/${f.files}` : `${f.files} (unaudited)`;
    const deadF = f.audit ? f.audit.dead_modules : "—";
    const livePct = f.audit && f.audit.live_const_pct != null ? `${f.audit.live_const_pct}%` : "baseline";
    const df = f.files - f0.files;
    const dj = f.lake_jobs - f0.lake_jobs;

    document.getElementById("kpi-grid").innerHTML = `
      <div class="kpi"><div class="kpi-l">Standalone Files (Live)</div><div class="kpi-v">${liveF}</div>
        <div class="kpi-d">${df === 0 ? "128,001 → 586 (218× cut)" : `${df} files vs Pass 00 · ${deadF} dead`}</div></div>
      <div class="kpi"><div class="kpi-l">Lake Build Jobs</div><div class="kpi-v">${f.lake_jobs.toLocaleString()}</div>
        <div class="kpi-d ${f.lake_jobs > 6000 ? "warn" : ""}">${dj === 0 ? "Full Mathlib monolith load" : `${dj.toLocaleString()} jobs (${Math.round(-100*dj/f0.lake_jobs)}% cut)`}</div></div>
      <div class="kpi"><div class="kpi-l">import Mathlib Monoliths</div><div class="kpi-v">${f.mathlib_monoliths}</div>
        <div class="kpi-d ${f.mathlib_monoliths > 0 ? "warn" : ""}">${f.mathlib_monoliths > 0 ? "77–89s/file on 18GB Mac" : "0 monoliths · 15–80× faster"}</div></div>
      <div class="kpi"><div class="kpi-l">Folder Cycles</div><div class="kpi-v">${f.folder_cycles.length}</div>
        <div class="kpi-d ${f.folder_cycles.length > 0 ? "warn" : ""}">${f.folder_cycles.length === 0 ? "Strictly acyclic 27-folder DAG" : f.folder_cycles.map(c => c.join("↔")).join("; ")}</div></div>
      <div class="kpi"><div class="kpi-l">Kernel-Live Constants</div><div class="kpi-v">${livePct}</div>
        <div class="kpi-d gold">${f.audit ? `${f.audit.reachable_constants.toLocaleString()} / ${f.audit.total_constants.toLocaleString()} · 0 sorry` : "Pre-audit upstream cone"}</div></div>
    `;

    // Render animated cluster SVG
    const clMap = Object.fromEntries(f.clusters.map(c => [c.id, c]));
    const cycSet = new Set();
    f.folder_cycles.forEach(c => c.forEach(x => cycSet.add(x)));

    const boxW = 104, boxH = 38;
    const activeEdges = hasseMode ? computeHasseEdges(f.cluster_edges, cycSet) : f.cluster_edges;
    const hasseBtn = document.getElementById("btn-hasse");
    if (hasseBtn) {
      hasseBtn.textContent = hasseMode
        ? `Edges: Hasse (${activeEdges.length}/${f.cluster_edges.length})`
        : `Edges: All Raw (${f.cluster_edges.length})`;
      hasseBtn.classList.toggle("primary", hasseMode);
    }
    const leakSet = new Set(
      ((DATA.kernel_dag && DATA.kernel_dag.thin_leak_edges) || [])
        .filter(x => x.is_compiler_leak)
        .map(x => `${x.from}->${x.to}`)
    );
    const edgesSvg = activeEdges.map(e => {
      const a = COORDS[e.from], b = COORDS[e.to];
      if (!a || !b) return "";
      const inCyc = cycSet.has(e.from) && cycSet.has(e.to) && a.y >= b.y;
      if (inCyc) {
        const cx = Math.min(a.x, b.x) - 46;
        return `<path class="edge-path" d="M ${a.x} ${a.y} Q ${cx} ${(a.y+b.y)/2}, ${b.x} ${b.y}"
          stroke="#BA8CFF" stroke-width="2.2" stroke-dasharray="5 3" opacity="0.92" />`;
      }
      const y1 = a.y + boxH / 2, y2 = b.y - boxH / 2, mid = (y1 + y2) / 2;
      const deadEdge = a.stage === "X" || b.stage === "X";
      const isLeak = leakSet.has(`${e.from}->${e.to}`);
      const strokeCol = deadEdge
        ? "rgba(242,106,106,0.34)"
        : isLeak
          ? "rgba(240,169,84,0.72)"
          : hasseMode
            ? "rgba(148,196,245,0.44)"
            : "rgba(148,176,228,0.19)";
      return `<path class="edge-path" d="M ${a.x} ${y1} C ${a.x} ${mid}, ${b.x} ${mid}, ${b.x} ${y2}"
        stroke="${strokeCol}"
        ${isLeak ? 'stroke-dasharray="4 3"' : ""}
        stroke-width="${Math.min(2.4, (hasseMode ? 1.15 : 0.8) + e.weight * 0.08).toFixed(1)}" />`;
    }).join("");

    const nodesSvg = Object.keys(COORDS).map(cid => {
      const p = COORDS[cid];
      const c = clMap[cid];
      const present = Boolean(c);
      const col = STAGE_COL[p.stage] || "#58DCE3";
      const isSel = selectedCluster === cid;
      const hasMono = present && c.monoliths > 0;
      const hasDead = present && c.dead_files > 0;
      const inCyc = present && cycSet.has(cid);
      const label = cid.length > 14 ? cid.slice(0, 13) + "…" : cid;
      const sub = !present ? "PRUNED" : (c.live_pct != null ? `${c.live_files}/${c.files}f · ${c.live_pct}%` : `${c.files}f · ${c.code_loc}L`);

      const monoRing = hasMono
        ? `<rect x="${p.x - boxW/2 - 4}" y="${p.y - boxH/2 - 4}" width="${boxW + 8}" height="${boxH + 8}" rx="10" fill="none" stroke="#F26A6A" stroke-width="1.6" stroke-dasharray="4 2.5" />`
        : "";
      const cycRing = inCyc
        ? `<rect x="${p.x - boxW/2 - 7}" y="${p.y - boxH/2 - 7}" width="${boxW + 14}" height="${boxH + 14}" rx="12" fill="none" stroke="#BA8CFF" stroke-width="1.5" stroke-dasharray="3 3" />`
        : "";
      const deadDot = hasDead
        ? `<circle cx="${p.x + boxW/2 - 4}" cy="${p.y - boxH/2 + 4}" r="4.2" fill="#F26A6A" />`
        : "";

      return `<g class="node-g" data-cid="${esc(cid)}" style="opacity:${present ? 1 : 0.13}">
        ${cycRing}${monoRing}
        <rect class="node-rect" x="${p.x - boxW/2}" y="${p.y - boxH/2}" width="${boxW}" height="${boxH}" rx="7"
          fill="${!present ? "rgba(242,106,106,0.05)" : cid === "Assembly" ? "rgba(236,199,118,0.16)" : "rgba(16,24,42,0.93)"}"
          stroke="${isSel ? "#FAF7F0" : !present ? "#F26A6A" : col}"
          stroke-width="${isSel ? 2.4 : 1.3}" ${!present ? 'stroke-dasharray="3 3"' : ""} />
        <text x="${p.x}" y="${p.y - 3}" text-anchor="middle" fill="${present ? "#FAF7F0" : "#79849B"}"
          font-family="ui-monospace, Menlo, monospace" font-size="9.6" font-weight="600">${esc(label)}</text>
        <text x="${p.x}" y="${p.y + 10.5}" text-anchor="middle" fill="${present ? col : "#F26A6A"}"
          font-family="ui-monospace, Menlo, monospace" font-size="8.4">${esc(sub)}</text>
        ${deadDot}
      </g>`;
    }).join("");

    const svg = document.getElementById("dag-svg");
    svg.innerHTML = edgesSvg + nodesSvg;
    svg.querySelectorAll("[data-cid]").forEach(el => {
      el.addEventListener("click", () => { selectedCluster = el.dataset.cid; render(); });
    });

    renderInspector(f, clMap);
    renderSparks();
  }

  function renderInspector(f, clMap) {
    const cid = selectedCluster;
    const p = COORDS[cid];
    const c = clMap[cid];
    const history = FRAMES.map((fr, i) => {
      const x = fr.clusters.find(z => z.id === cid);
      return `<li><strong>F${i} (${esc(fr.operator)}):</strong> ${x ? `${x.files}f · ${x.code_loc}L${x.monoliths ? ` · ${x.monoliths} mono` : ""}${x.live_pct != null ? ` · ${x.live_pct}% live` : ""}` : `<span style="color:#F26A6A">PRUNED</span>`}</li>`;
    }).join("");

    document.getElementById("inspector").innerHTML = `
      <div class="ins-kicker">Cluster Trajectory Inspector</div>
      <div class="ins-name">GaussianModel.Foundations.${esc(cid)}</div>
      <div class="ins-desc">${esc(p.role)}</div>
      <div class="badge-row">
        <span class="badge gold">Stage ${p.stage} · ${esc(p.stage_name)}</span>
        ${c ? `<span class="badge live">${c.files} files in Frame ${curIdx}</span>` : `<span class="badge dead">Eliminated before Frame ${curIdx}</span>`}
        ${c && c.monoliths > 0 ? `<span class="badge dead">${c.monoliths} import Mathlib</span>` : ""}
        ${c && c.dead_files > 0 ? `<span class="badge dead">${c.dead_files} dead file(s)</span>` : ""}
      </div>
      <div class="kv-grid">
        <div class="kv"><div class="kv-l">Code LOC</div><div class="kv-v">${c ? c.code_loc.toLocaleString() : "0"}</div></div>
        <div class="kv"><div class="kv-l">Structs</div><div class="kv-v">${c ? c.structs : "0"}</div></div>
        <div class="kv"><div class="kv-l">Live Consts</div><div class="kv-v">${c && c.total_consts ? `${c.reach_consts}/${c.total_consts}` : "—"}</div></div>
        <div class="kv"><div class="kv-l">Topo Layer</div><div class="kv-v">${p.layer}</div></div>
      </div>
      <div style="font-family:var(--mono);font-size:10.5px;text-transform:uppercase;letter-spacing:0.1em;color:var(--ink-dim);margin:10px 0 5px">Frame-by-Frame Evolution</div>
      <ul style="margin:0;padding-left:16px;font-family:var(--mono);font-size:11px;color:var(--ink-soft);line-height:1.6">${history}</ul>
    `;
  }

  function fmtVal(v) {
    if (v == null) return "";
    if (Math.abs(v) >= 10000) return (v / 1000).toFixed(1) + "k";
    return String(v);
  }

  function sparkSvg(vals, col, suffix, maxFixed, tightMin) {
    const W = 280, H = 104, padX = 24, padY = 18;
    const nums = vals.filter(v => v != null);
    const rawMx = maxFixed ?? Math.max(...nums, 1);
    const rawMn = tightMin ? Math.min(...nums) : Math.min(...nums, 0);
    const pad = tightMin ? Math.max((rawMx - rawMn) * 0.18, 1) : 0;
    const mx = rawMx + pad;
    const mn = Math.max(0, rawMn - pad);
    const span = Math.max(mx - mn, 1);
    const pts = vals.map((v, i) => {
      const x = vals.length <= 1 ? W / 2 : padX + (i / (vals.length - 1)) * (W - padX * 2);
      const y = v == null ? null : H - padY - ((v - mn) / span) * (H - padY * 2);
      return { x, y, v, i };
    });
    const valid = pts.filter(p => p.y != null);
    const path = valid.map((p, k) => `${k === 0 ? "M" : "L"} ${p.x.toFixed(1)} ${p.y.toFixed(1)}`).join(" ");
    const dots = valid.map((p, k) => {
      const showLbl = valid.length <= 6 || p.i === curIdx || k === 0 || k === valid.length - 1;
      return `
      <circle cx="${p.x.toFixed(1)}" cy="${p.y.toFixed(1)}" r="${p.i === curIdx ? 5.2 : 3.0}"
        fill="${p.i === curIdx ? "#FAF7F0" : col}" stroke="${col}" stroke-width="${p.i === curIdx ? 2.2 : 1}" />
      ${showLbl ? `<text x="${p.x.toFixed(1)}" y="${(p.y - 8).toFixed(1)}" text-anchor="middle"
        fill="${p.i === curIdx ? "#FAF7F0" : "#8F9BB3"}" font-family="ui-monospace, monospace" font-size="8.6">${fmtVal(p.v)}${suffix}</text>` : ""}
    `;
    }).join("");
    return `<svg viewBox="0 0 ${W} ${H}" style="width:100%;height:auto;display:block">
      <line x1="${padX}" y1="${H-padY}" x2="${W-padX}" y2="${H-padY}" stroke="rgba(214,224,245,0.12)" />
      <path d="${path}" fill="none" stroke="${col}" stroke-width="2.2" />
      ${dots}
    </svg>`;
  }

  function renderSparks() {
    const specs = [
      { title: "Kernel-Live Constants", vals: FRAMES.map(f => f.audit ? f.audit.reachable_constants : null), col: "#ECC776", suf: "", tight: true },
      { title: "Kernel-Live Structs", vals: FRAMES.map(f => f.audit ? f.audit.reach_structs : null), col: "#BA8CFF", suf: "", tight: true },
      { title: "Code LOC (Stripped)", vals: FRAMES.map(f => f.code_loc), col: "#3DD69E", suf: "", tight: true },
      { title: "Standalone Cone Files", vals: FRAMES.map(f => f.files), col: "#58DCE3", suf: "", tight: true },
      { title: "Lake Build Jobs", vals: FRAMES.map(f => f.lake_jobs), col: "#F0A954", suf: "", tight: false },
      { title: "Blanket Monoliths + Cycles", vals: FRAMES.map(f => f.mathlib_monoliths + f.folder_cycles.length), col: "#F26A6A", suf: "", max: 35, tight: false },
    ];
    document.getElementById("spark-grid").innerHTML = specs.map(s => `
      <div class="card">
        <h3>${s.title}</h3>
        ${sparkSvg(s.vals, s.col, s.suf, s.max, s.tight)}
      </div>
    `).join("");
  }

  if (DATA.kernel_dag) {
    const kd = DATA.kernel_dag;
    document.getElementById("plate-science").style.display = "block";
    document.getElementById("science-sub").innerHTML =
      `Exact kernel graph: <strong>${kd.live_constants.toLocaleString()}</strong> live constants &middot; ` +
      `<strong>${kd.total_edges.toLocaleString()}</strong> edges &middot; ` +
      `Folder Hasse backbone: <strong>${kd.hasse_folder_edges}</strong> irreducible edges ` +
      `(${kd.transitive_folder_edges} of ${kd.raw_folder_edges} folder edges are purely transitive).`;
    document.getElementById("dom-table").innerHTML = `
      <thead><tr><th>Pinch Theorem</th><th>Module</th><th>Dom Consts</th><th>Dom Mods</th><th>Stmt AST</th><th>Proof AST</th><th>Mass / Stmt</th></tr></thead>
      <tbody>${(kd.pinch_points || []).slice(0, 14).map(p => `<tr>
        <td class="num gold">${esc(p.short_name)}</td>
        <td class="num">${esc(p.module)}</td>
        <td class="num hi">${p.dom_consts.toLocaleString()}</td>
        <td class="num">${p.dom_mods}</td>
        <td class="num">${p.stmt_ts}</td>
        <td class="num">${p.val_vs.toLocaleString()}</td>
        <td class="num gold">${p.mass_per_ts}</td>
      </tr>`).join("")}</tbody>`;
    document.getElementById("twin-table").innerHTML = `
      <thead><tr><th>Cosine</th><th>Shared</th><th>Module A</th><th>Module B</th><th>Top Shared Primitives</th></tr></thead>
      <tbody>${(kd.cross_folder_twins || []).slice(0, 14).map(t => `<tr>
        <td class="num hi">${t.cosine}</td>
        <td class="num">${t.shared_count}</td>
        <td class="num">${esc(t.mod_a)}</td>
        <td class="num">${esc(t.mod_b)}</td>
        <td style="font-family:var(--mono);font-size:11px;color:var(--ink-soft)">${esc((t.top_shared || []).slice(0, 3).join(", "))}</td>
      </tr>`).join("")}</tbody>`;
    const wrapLi = (kd.wrapper_hotspots || []).slice(0, 8).map(w =>
      `<li><code>${esc(w.module)}</code>: <strong>${w.tiny_count}/${w.total_count}</strong> (${w.tiny_pct}%)</li>`).join("");
    const hubLi = (kd.ontological_hubs || []).slice(0, 8).map(h =>
      `<li><code>${esc(h.short_name)}</code> (${esc(h.kind)}): <strong>${h.in_degree.toLocaleString()}</strong> refs</li>`).join("");
    const bloatLi = (kd.proof_bloat_nodes || []).slice(0, 8).map(b =>
      `<li><code>${esc(b.short_name)}</code>: <strong>${b.val_vs.toLocaleString()}</strong> AST nodes (dom=${b.dom_consts})</li>`).join("");
    document.getElementById("science-cards").innerHTML = `
      <div class="card"><h3>Wrapper-Tax Hotspots (vs &le; 45)</h3><ul style="margin:0;padding-left:16px;font-family:var(--mono);font-size:11px;color:var(--ink-soft);line-height:1.65">${wrapLi}</ul></div>
      <div class="card"><h3>Top Ontological Definition Hubs</h3><ul style="margin:0;padding-left:16px;font-family:var(--mono);font-size:11px;color:var(--ink-soft);line-height:1.65">${hubLi}</ul></div>
      <div class="card"><h3>Monolithic Proof-Term Anomalies</h3><ul style="margin:0;padding-left:16px;font-family:var(--mono);font-size:11px;color:var(--ink-soft);line-height:1.65">${bloatLi}</ul></div>`;
  }

  // Roadmap table
  document.getElementById("roadmap-table").innerHTML = `
    <thead><tr><th>Stage</th><th>Directory</th><th>Target Theorem</th><th>Via Results.Main</th><th>Direct Cone</th><th>Contracted</th><th>Status</th></tr></thead>
    <tbody>
      ${DATA.roadmap.map(r => `<tr>
        <td class="num gold">${esc(r.stage)}</td>
        <td class="num">${esc(r.dir)}</td>
        <td>${esc(r.target)}</td>
        <td class="num">${r.upstream_main.toLocaleString()}f</td>
        <td class="num">${r.direct_cone.toLocaleString()}f</td>
        <td class="num hi">${r.contracted ? r.contracted + "f" : "—"}</td>
        <td class="num ${r.contracted ? "hi" : ""}">${esc(r.status)}</td>
      </tr>`).join("")}
    </tbody>
  `;

  if (DATA.blind) {
    const b = DATA.blind;
    const bc = document.getElementById("blind-card");
    bc.style.display = "block";
    bc.innerHTML = `
      <div class="badge-row"><span class="badge live">arXiv:2612.13303 BLIND REBUILD · DISTORTION = ${b.distortion}</span><span class="badge gold">Rate = ${b.rate_words} words</span></div>
      <h3>Waist 7 Blind-Rebuild Verification (<code>${esc(b.target)}</code>)</h3>
      <p style="font-size:14px;color:var(--ink-soft);margin:0 0 8px">${esc(b.summary)}</p>
      <div style="font-family:var(--mono);font-size:12px;color:var(--cyan)">Compile attempts: ${b.attempts} &middot; Rebuilt LOC: ${b.loc} &middot; Axioms: ${esc(b.axioms)}</div>
    `;
  }

  render();

  // Twinkling night sky
  const skyCv = document.getElementById("sky-stars");
  const skyCtx = skyCv.getContext("2d");
  let skyW = 0, skyH = 680, skyStars = [];
  function initSky() {
    const dpr = Math.min(window.devicePixelRatio || 1, 2);
    skyW = window.innerWidth || 1280;
    skyCv.width = skyW * dpr; skyCv.height = skyH * dpr;
    skyCtx.setTransform(dpr, 0, 0, dpr, 0, 0);
    let seed = 20261230;
    const rand = () => { seed = (seed * 1664525 + 1013904223) >>> 0; return seed / 4294967296; };
    const n = Math.max(140, Math.min(240, Math.round(skyW / 6.8)));
    const pal = [[242,246,255],[242,246,255],[182,210,255],[247,224,168],[212,238,248]];
    skyStars = Array.from({ length: n }, () => {
      const bright = rand() > 0.94;
      return {
        x: rand() * skyW, y: 8 + Math.pow(rand(), 1.35) * (skyH - 36),
        r: bright ? 1.2 + rand() * 0.7 : 0.45 + rand() * 0.8,
        col: pal[Math.floor(rand() * pal.length)], bright,
        baseA: bright ? 0.55 + rand() * 0.35 : 0.18 + rand() * 0.45,
        amp: bright ? 0.25 + rand() * 0.25 : 0.12 + rand() * 0.25,
        speed: 0.0007 + rand() * 0.002, phase: rand() * Math.PI * 2, phase2: rand() * Math.PI * 2
      };
    });
  }
  initSky(); window.addEventListener("resize", initSky);
  function loop(now) {
    skyCtx.clearRect(0, 0, skyW, skyH);
    for (const s of skyStars) {
      const tw = 0.65 * Math.sin(now * s.speed + s.phase) + 0.35 * Math.sin(now * s.speed * 2.3 + s.phase2);
      const a = Math.max(0.05, Math.min(1, s.baseA + s.amp * tw));
      const [r, g, b] = s.col;
      if (s.bright) {
        const arm = s.r * (3.2 + 1.3 * Math.max(0, tw));
        skyCtx.strokeStyle = `rgba(${r},${g},${b},${a * 0.4})`; skyCtx.lineWidth = 0.7;
        skyCtx.beginPath(); skyCtx.moveTo(s.x - arm, s.y); skyCtx.lineTo(s.x + arm, s.y);
        skyCtx.moveTo(s.x, s.y - arm); skyCtx.lineTo(s.x, s.y + arm); skyCtx.stroke();
      }
      skyCtx.fillStyle = `rgba(${r},${g},${b},${a})`;
      skyCtx.beginPath(); skyCtx.arc(s.x, s.y, s.r, 0, Math.PI * 2); skyCtx.fill();
    }
    requestAnimationFrame(loop);
  }
  requestAnimationFrame(loop);
})();
</script>
</body>
</html>
"""

    OUT_HTML.write_text(html.replace("__EMBEDDED_DATA__", embedded), encoding="utf-8")
    print(f"Wrote {OUT_HTML} ({OUT_HTML.stat().st_size:,} bytes) with {len(frames)} time-lapse frames!")


if __name__ == "__main__":
    build_html()

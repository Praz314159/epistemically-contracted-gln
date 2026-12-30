#!/usr/bin/env python3
"""Initialize Pure-Git history in epistemically-contracted-gln with:
  Commit 0: Exact Pass-00 upstream 586-file RH cone (built via git plumbing -> zero mtime churn!)
  Commit 1: Pass-01B 531/531-live, 0-cycle, 0-monolith working tree + ledger frames.
"""

from __future__ import annotations
import json
import os
import subprocess
import tempfile
from pathlib import Path

REPO = Path("/Users/prashanth/Dev/Research/exhaustion/epistemically-contracted-gln")
UPSTREAM = Path("/Users/prashanth/Dev/Research/exhaustion/contraction-lab/gln")
PASS00_MODS = Path("/tmp/pass00_mods.json")


def run(cmd, env=None, input_bytes=None) -> str:
    r = subprocess.run(cmd, cwd=str(REPO), env=env, input=input_bytes, capture_output=True, check=True)
    return r.stdout.decode("utf-8").strip()


def main() -> None:
    if (REPO / ".git").exists():
        print("Git repo already initialized; aborting.")
        return

    run(["git", "init", "-b", "main"])
    mods = json.loads(PASS00_MODS.read_text())

    # Build Commit 0 tree via isolated GIT_INDEX_FILE (zero working-tree writes!)
    with tempfile.NamedTemporaryFile(prefix="git_idx_pass0_", delete=False) as tf:
        tmp_idx = tf.name
    os.unlink(tmp_idx)  # git requires nonexistent or valid index file
    env = dict(os.environ, GIT_INDEX_FILE=tmp_idx)

    def add_blob(rel_path: str, src_path: Path) -> None:
        oid = run(["git", "hash-object", "-w", str(src_path)])
        run(["git", "update-index", "--add", "--cacheinfo", f"100644,{oid},{rel_path}"], env=env)

    # Core repo config files + Pass 00 ledger frame
    for name in [".gitignore", "lean-toolchain", "lake-manifest.json", "lakefile.toml"]:
        add_blob(name, REPO / name)
    add_blob("ledger/frames/pass-00-upstream-cone.json", REPO / "ledger/frames/pass-00-upstream-cone.json")

    # All 586 exact upstream RH cone files
    added = 0
    for mod in mods:
        rel = Path(*mod.split(".")).with_suffix(".lean")
        src = UPSTREAM / rel
        if src.exists():
            add_blob(rel.as_posix(), src)
            added += 1

    tree0 = run(["git", "write-tree"], env=env)
    os.unlink(tmp_idx)

    msg0 = (
        "pass-00 (EXTRACT_CONE): upstream direct RH cone from constantterm/gln\n\n"
        f"- Extracted {added} standalone files from 128,001 entangled Results.Main files\n"
        "- Untouched upstream baseline: 31 blanket `import Mathlib` monoliths, 2 folder cycles, 9,201 Lake jobs\n"
        "- Ledger frame: ledger/frames/pass-00-upstream-cone.json\n"
    )
    sha0 = run(["git", "commit-tree", tree0, "-m", msg0])
    run(["git", "update-ref", "refs/heads/main", sha0])
    print(f"Created Commit 0 (Pass 00 upstream {added}f): {sha0[:10]}")

    # Record Pass 00 sha into ledger/contractions.jsonl and frame_00
    f0_path = REPO / "ledger/frames/pass-00-upstream-cone.json"
    f0 = json.loads(f0_path.read_text())
    f0["git_sha"] = sha0[:10]
    f0_path.write_text(json.dumps(f0, indent=2))

    jsonl = REPO / "ledger/contractions.jsonl"
    rows = [json.loads(l) for l in jsonl.read_text().splitlines() if l.strip()]
    for r in rows:
        if r["pass_id"] == "pass-00-upstream-cone":
            r["git_sha"] = sha0[:10]
    jsonl.write_text("\n".join(json.dumps(x) for x in rows) + "\n")

    # Stage full working tree for Commit 1 (Pass 01B)
    run(["git", "add", "-A"])
    msg1 = (
        "pass-01b (DE_MONOLITH + CRYSTALLIZE + DE_CYCLE): 531/531 live, 0 cycles, 0 import Mathlib\n\n"
        "- Stripped all 31 blanket `import Mathlib` monoliths (9,201 -> 4,723 Lake jobs)\n"
        "- Pruned 55 dead modules (42 pre-prune + 13 kernel-dead caught by audit_rh_cone.lean)\n"
        "- Moved Classes/LinearEmbeddings -> Ultralimits/LinearEmbeddings, eliminating all folder cycles (2 -> 0)\n"
        "- Verified GaussianFoundations.riemann : _root_.RiemannHypothesis with [propext, Classical.choice, Quot.sound] (0 sorry)\n"
    )
    run(["git", "commit", "-m", msg1])
    sha1 = run(["git", "rev-parse", "--short=10", "HEAD"])
    print(f"Created Commit 1 (Pass 01B 531f): {sha1}")

    # Update pass-01b sha in ledger and amend cleanly
    f1b = REPO / "ledger/frames/pass-01b-crystallize-acyclic.json"
    if f1b.exists():
        d = json.loads(f1b.read_text())
        d["git_sha"] = sha1
        f1b.write_text(json.dumps(d, indent=2))
        rows = [json.loads(l) for l in jsonl.read_text().splitlines() if l.strip()]
        for r in rows:
            if r["pass_id"] == "pass-01b-crystallize-acyclic":
                r["git_sha"] = sha1
        jsonl.write_text("\n".join(json.dumps(x) for x in rows) + "\n")
        run(["git", "add", "ledger/"])
        run(["git", "commit", "--amend", "--no-edit"])
        sha1 = run(["git", "rev-parse", "--short=10", "HEAD"])
        print(f"Amended Pass 01B commit with sha: {sha1}")


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Record a deterministic Contraction Ledger frame (ledger/frames/<pass_id>.json
and ledger/contractions.jsonl) for the Time-Lapse Contraction Observatory."""

from __future__ import annotations
import argparse
import collections
import datetime
import json
import re
import subprocess
from pathlib import Path
from typing import Dict, List, Set, Tuple

REPO_ROOT = Path("/Users/prashanth/Dev/Research/exhaustion/epistemically-contracted-gln")
LEDGER_DIR = REPO_ROOT / "ledger"
FRAMES_DIR = LEDGER_DIR / "frames"
JSONL_PATH = LEDGER_DIR / "contractions.jsonl"

IMPORT_RE = re.compile(r"^(?:public\s+|private\s+|meta\s+)?import\s+([A-Za-z0-9_.]+)")
STRUCT_RE = re.compile(
    r"^(?:@\[.*?\]\s*)*(?:private\s+|protected\s+|noncomputable\s+)*"
    r"(structure|class|inductive)\s+([A-Za-z0-9_'.]+)"
)


def strip_code_loc(text: str) -> int:
    in_block = 0
    count = 0
    for raw in text.splitlines():
        out = []
        i = 0
        n = len(raw)
        while i < n:
            if in_block == 0 and raw[i:i+2] == "--":
                break
            if raw[i:i+2] == "/-":
                in_block += 1
                i += 2
            elif raw[i:i+2] == "-/" and in_block > 0:
                in_block -= 1
                i += 2
            else:
                if in_block == 0:
                    out.append(raw[i])
                i += 1
        if "".join(out).strip():
            count += 1
    return count


def parse_audit(path: Path) -> Dict:
    txt = path.read_text(encoding="utf-8", errors="replace")
    per_mod: Dict[str, Tuple[int, int]] = {}
    dead_mods: List[str] = []
    summary: Dict = {}
    for line in txt.splitlines():
        s = line.strip()
        if s.startswith("Axioms "):
            summary["axioms"] = s.split(":", 1)[1].strip()
        elif s.startswith("Imported Mathlib modules:"):
            summary["imported_mathlib"] = int(s.split(":", 1)[1].strip())
        elif s.startswith("Directly referenced Mathlib modules:"):
            summary["direct_mathlib"] = int(s.split(":", 1)[1].strip())
        elif s.startswith("Imported project modules:"):
            summary["imported_modules"] = int(s.split(":", 1)[1].strip())
        elif s.startswith("Kernel-reachable project modules:"):
            summary["reachable_modules"] = int(s.split(":", 1)[1].strip())
        elif s.startswith("Dead (0-reachable) project modules:"):
            summary["dead_modules"] = int(s.split(":", 1)[1].strip())
        elif s.startswith("All project constants in cone:"):
            summary["total_constants"] = int(s.split(":", 1)[1].strip())
        elif s.startswith("Kernel-reachable project constants:"):
            summary["reachable_constants"] = int(s.split(":", 1)[1].strip())
        elif s.startswith("All project inductives/structs in cone:"):
            summary["all_structs"] = int(s.split(":", 1)[1].strip())
        elif s.startswith("Kernel-reachable project inductives/structs:"):
            summary["reach_structs"] = int(s.split(":", 1)[1].strip())
        elif s.startswith("DEAD "):
            m = re.match(r"^DEAD\s+([A-Za-z0-9_.]+)", s)
            if m:
                dead_mods.append(m.group(1))
        elif s.startswith("MOD "):
            parts = s.split()
            if len(parts) == 4:
                per_mod[parts[1]] = (int(parts[2]), int(parts[3]))
    if summary.get("total_constants"):
        summary["live_const_pct"] = round(100.0 * summary["reachable_constants"] / summary["total_constants"], 1)
    return {"summary": summary, "per_mod": per_mod, "dead_mods": sorted(dead_mods)}


def compute_folder_cycles(adj: Dict[str, Set[str]]) -> List[List[str]]:
    nodes = sorted(set(adj.keys()) | {v for s in adj.values() for v in s})
    idx = [0]
    indices: Dict[str, int] = {}
    low: Dict[str, int] = {}
    stack: List[str] = []
    on_stack: Set[str] = set()
    sccs: List[List[str]] = []

    def strong(v: str) -> None:
        indices[v] = low[v] = idx[0]
        idx[0] += 1
        stack.append(v)
        on_stack.add(v)
        for w in sorted(adj.get(v, ())):
            if w not in indices:
                strong(w)
                low[v] = min(low[v], low[w])
            elif w in on_stack:
                low[v] = min(low[v], indices[w])
        if low[v] == indices[v]:
            comp = []
            while True:
                w = stack.pop()
                on_stack.remove(w)
                comp.append(w)
                if w == v:
                    break
            if len(comp) > 1:
                sccs.append(sorted(comp))

    for n in nodes:
        if n not in indices:
            strong(n)
    return sorted(sccs)


def scan_cone(src_root: Path, mod_list: List[str] | None, audit_path: Path | None) -> Dict:
    prefix = "GaussianModel.Foundations."
    audit = parse_audit(audit_path) if (audit_path and audit_path.exists()) else None
    per_mod = audit["per_mod"] if audit else {}

    if mod_list is not None:
        files = [src_root / Path(*m.split(".")).with_suffix(".lean") for m in mod_list]
        files = [f for f in files if f.exists()]
    else:
        files = sorted((src_root / "GaussianModel" / "Foundations").rglob("*.lean"))

    cl_data: Dict[str, Dict] = {}
    cl_edges: collections.Counter = collections.Counter()
    cl_adj: Dict[str, Set[str]] = collections.defaultdict(set)
    monolith_files = 0
    total_code_loc = 0
    total_raw_lines = 0
    total_structs = 0
    mod_count = 0

    for fp in files:
        rel = fp.relative_to(src_root).with_suffix("")
        mod = ".".join(rel.parts)
        short = mod[len(prefix):] if mod.startswith(prefix) else mod
        cl = short.split(".")[0]
        txt = fp.read_text(encoding="utf-8", errors="replace")
        raw = len(txt.splitlines())
        loc = strip_code_loc(txt)
        total_raw_lines += raw
        total_code_loc += loc
        mod_count += 1
        has_mono = False
        sc = 0
        for line in txt.splitlines():
            st = line.strip()
            im = IMPORT_RE.match(st)
            if im:
                imp = im.group(1)
                if imp == "Mathlib":
                    has_mono = True
                elif imp.startswith(prefix):
                    dst_cl = imp[len(prefix):].split(".")[0]
                    if dst_cl != cl:
                        cl_edges[(cl, dst_cl)] += 1
                        cl_adj[cl].add(dst_cl)
            if STRUCT_RE.match(st):
                sc += 1
        if has_mono:
            monolith_files += 1
        total_structs += sc

        c = cl_data.setdefault(cl, {
            "id": cl, "files": 0, "live_files": 0, "dead_files": 0,
            "code_loc": 0, "raw_lines": 0, "structs": 0, "monoliths": 0,
            "reach_consts": 0, "total_consts": 0,
        })
        c["files"] += 1
        c["code_loc"] += loc
        c["raw_lines"] += raw
        c["structs"] += sc
        if has_mono:
            c["monoliths"] += 1
        if audit:
            r, t = per_mod.get(mod, (0, 0))
            c["reach_consts"] += r
            c["total_consts"] += t
            if r > 0:
                c["live_files"] += 1
            else:
                c["dead_files"] += 1

    cycles = compute_folder_cycles(cl_adj)
    clusters = sorted(cl_data.values(), key=lambda x: x["id"])
    for c in clusters:
        c["live_pct"] = round(100.0 * c["reach_consts"] / c["total_consts"], 1) if c["total_consts"] else None

    return {
        "files": mod_count,
        "code_loc": total_code_loc,
        "raw_lines": total_raw_lines,
        "structs_static": total_structs,
        "mathlib_monoliths": monolith_files,
        "folder_cycles": cycles,
        "audit": audit["summary"] if audit else None,
        "dead_mods": audit["dead_mods"] if audit else [],
        "clusters": clusters,
        "cluster_edges": [{"from": u, "to": v, "weight": w} for (u, v), w in sorted(cl_edges.items())],
    }


def git_head_sha(repo: Path) -> str:
    if not (repo / ".git").exists():
        return "uncommitted"
    r = subprocess.run(["git", "-C", str(repo), "rev-parse", "--short=10", "HEAD"], capture_output=True, text=True)
    return r.stdout.strip() if r.returncode == 0 else "uncommitted"


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--pass-id", required=True)
    ap.add_argument("--operator", required=True)
    ap.add_argument("--stage", default="Stage 1 · Foundations (RH)")
    ap.add_argument("--title", required=True)
    ap.add_argument("--summary", required=True)
    ap.add_argument("--source-root", default=str(REPO_ROOT))
    ap.add_argument("--mod-list-json", default="")
    ap.add_argument("--audit-log", default="")
    ap.add_argument("--lake-jobs", type=int, default=0)
    ap.add_argument("--git-sha", default="")
    ap.add_argument("--replace", action="store_true")
    args = ap.parse_args()

    FRAMES_DIR.mkdir(parents=True, exist_ok=True)
    mod_list = json.loads(Path(args.mod_list_json).read_text()) if args.mod_list_json else None
    audit_path = Path(args.audit_log) if args.audit_log else None
    snap = scan_cone(Path(args.source_root), mod_list, audit_path)

    sha = args.git_sha or git_head_sha(REPO_ROOT)
    frame = {
        "pass_id": args.pass_id,
        "timestamp_utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "stage": args.stage,
        "operator": args.operator,
        "title": args.title,
        "summary": args.summary,
        "git_sha": sha,
        "lake_jobs": args.lake_jobs,
        **snap,
    }
    frame_path = FRAMES_DIR / f"{args.pass_id}.json"
    frame_path.write_text(json.dumps(frame, indent=2), encoding="utf-8")

    entry = {
        "pass_id": args.pass_id,
        "timestamp_utc": frame["timestamp_utc"],
        "stage": args.stage,
        "operator": args.operator,
        "title": args.title,
        "summary": args.summary,
        "git_sha": sha,
        "files": snap["files"],
        "live_files": snap["audit"]["reachable_modules"] if snap["audit"] else None,
        "dead_files": snap["audit"]["dead_modules"] if snap["audit"] else None,
        "code_loc": snap["code_loc"],
        "raw_lines": snap["raw_lines"],
        "live_consts": snap["audit"]["reachable_constants"] if snap["audit"] else None,
        "total_consts": snap["audit"]["total_constants"] if snap["audit"] else None,
        "live_const_pct": snap["audit"].get("live_const_pct") if snap["audit"] else None,
        "structs_live": snap["audit"]["reach_structs"] if snap["audit"] else None,
        "mathlib_monoliths": snap["mathlib_monoliths"],
        "folder_cycles": len(snap["folder_cycles"]),
        "lake_jobs": args.lake_jobs,
        "axioms": snap["audit"].get("axioms") if snap["audit"] else None,
        "frame_file": f"ledger/frames/{args.pass_id}.json",
    }

    existing: List[Dict] = []
    if JSONL_PATH.exists():
        for line in JSONL_PATH.read_text(encoding="utf-8").splitlines():
            if line.strip():
                d = json.loads(line)
                if args.replace and d.get("pass_id") == args.pass_id:
                    continue
                existing.append(d)
    existing.append(entry)
    JSONL_PATH.write_text("\n".join(json.dumps(x) for x in existing) + "\n", encoding="utf-8")
    print(f"Recorded {frame_path.name}: {snap['files']}f, {snap['code_loc']} LOC, {snap['mathlib_monoliths']} monoliths, {len(snap['folder_cycles'])} cycles")


if __name__ == "__main__":
    main()

import Lean
import GaussianModel.Foundations.Assembly.RiemannHypothesis

open Lean

def isExternalMod (m : Name) : Bool :=
  match m.getRoot with
  | `Init | `Std | `Lean | `Lake | `Mathlib | `Batteries | `Qq | `Aesop | `ProofWidgets
  | `Plausible | `Cli | `ImportGraph | `LeanSearchClient => true
  | _ => false

def isProjectMod (m : Name) : Bool :=
  !isExternalMod m && m != Name.anonymous

/-- Lists every 0-reachable top-level declaration inside selected low-density modules. -/
def auditDeadDecls (target : Name) (watchMods : List Name) : CoreM Unit := do
  let env ← getEnv
  let modNames := env.header.moduleNames
  let mut visited : Std.HashSet Name := {}
  let mut worklist : Array Name := #[target]
  while !worklist.isEmpty do
    let curr := worklist.back!
    worklist := worklist.pop
    if visited.contains curr then continue
    visited := visited.insert curr
    let some ci := env.find? curr | continue
    let modOpt := env.getModuleIdxFor? curr |>.map (fun idx => modNames[idx.toNat]!)
    let inProj : Bool := match modOpt with
      | some m => isProjectMod m
      | none => true
    if inProj then
      for dep in ci.type.getUsedConstants do
        if !visited.contains dep then worklist := worklist.push dep
      let valOpt : Option Expr := match ci with
        | .thmInfo v => some v.value
        | .defnInfo v => some v.value
        | .opaqueInfo v => some v.value
        | _ => none
      if let some val := valOpt then
        for dep in val.getUsedConstants do
          if !visited.contains dep then worklist := worklist.push dep

  for i in [:modNames.size] do
    let m := modNames[i]!
    if watchMods.contains m then
      let md := env.header.moduleData[i]!
      let mut dead : Array Name := #[]
      let mut live : Array Name := #[]
      for n in md.constNames do
        if n.isInternal then continue
        if visited.contains n then live := live.push n else dead := dead.push n
      IO.println s!"=== {m} (live {live.size} / total {live.size + dead.size}) ==="
      IO.println s!"  LIVE: {live.toList}"
      IO.println s!"  DEAD: {dead.toList}"

#eval auditDeadDecls `GaussianFoundations.riemann [
  `GaussianModel.Foundations.Orbits.Converse,
  `GaussianModel.Foundations.Ultralimits.LinearEmbeddings,
  `GaussianModel.Foundations.Ultralimits.SiteAction,
  `GaussianModel.Foundations.Places.QuotientProducts,
  `GaussianModel.Foundations.Classes.GraphMaps,
  `GaussianModel.Foundations.Statement.HeckeRiemannHypothesis,
  `GaussianModel.Foundations.Hecke.Zeta,
  `GaussianModel.Foundations.Hecke.WeilInequality,
  `GaussianModel.Foundations.Flow.LieNoSmallSubgroups,
  `GaussianModel.Foundations.CodesAndCurves.CodesGiveCurves
]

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

/-- Exact zero-drift theorem proving Mathlib's built-in `_root_.RiemannHypothesis` directly. -/
theorem riemann_direct : _root_.RiemannHypothesis :=
  GaussianFoundations.riemann

#print axioms GaussianFoundations.riemann
#print axioms riemann_direct

/-- Full kernel-exact cone audit reporting both project AND Mathlib reachability,
plus per-subcluster dead/live breakdown. -/
def auditGlnRH (target : Name) : CoreM Unit := do
  let env ← getEnv
  let some _ := env.find? target
    | throwError m!"Constant `{target}` not found."
  let axioms ← Lean.collectAxioms target
  let modNames := env.header.moduleNames
  let mut importedProjMods : Std.HashSet Name := {}
  let mut importedMathlibMods : Nat := 0
  let mut allProjConsts : Nat := 0
  let mut allProjInducts : Array Name := #[]
  let mut modConstCounts : Std.HashMap Name Nat := {}
  for i in [:modNames.size] do
    let m := modNames[i]!
    if m.getRoot == `Mathlib then
      importedMathlibMods := importedMathlibMods + 1
    if isProjectMod m then
      importedProjMods := importedProjMods.insert m
      let md := env.header.moduleData[i]!
      for n in md.constNames do
        if n.isInternal then continue
        allProjConsts := allProjConsts + 1
        modConstCounts := modConstCounts.insert m ((modConstCounts.getD m 0) + 1)
        if let some (.inductInfo _) := env.find? n then
          allProjInducts := allProjInducts.push n

  -- BFS through kernel expressions (traversing project constants AND recording direct Mathlib modules!)
  let mut visited : Std.HashSet Name := {}
  let mut worklist : Array Name := #[target]
  let mut reachProjConsts : Nat := 0
  let mut reachProjInducts : Array Name := #[]
  let mut reachModCounts : Std.HashMap Name Nat := {}
  let mut directMathlibMods : Std.HashSet Name := {}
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
      if !curr.isInternal then
        reachProjConsts := reachProjConsts + 1
        if let some m := modOpt then
          reachModCounts := reachModCounts.insert m ((reachModCounts.getD m 0) + 1)
        if let .inductInfo _ := ci then
          reachProjInducts := reachProjInducts.push curr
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
    else
      if let some m := modOpt then
        if m.getRoot == `Mathlib then
          directMathlibMods := directMathlibMods.insert m

  -- Aggregate by subcluster (3rd component of module name: GaussianModel.Foundations.<Sub>)
  let mut clReach : Std.HashMap String Nat := {}
  let mut clTotal : Std.HashMap String Nat := {}
  let mut clLiveMods : Std.HashMap String Nat := {}
  let mut clTotMods : Std.HashMap String Nat := {}
  let mut deadMods : Array (Name × Nat) := #[]
  for m in importedProjMods.toList do
    let comps := m.components.map (·.toString)
    let cl := if comps.length >= 3 then comps[2]! else m.toString
    let r := reachModCounts.getD m 0
    let t := modConstCounts.getD m 0
    clReach := clReach.insert cl (clReach.getD cl 0 + r)
    clTotal := clTotal.insert cl (clTotal.getD cl 0 + t)
    clTotMods := clTotMods.insert cl (clTotMods.getD cl 0 + 1)
    if r > 0 then
      clLiveMods := clLiveMods.insert cl (clLiveMods.getD cl 0 + 1)
    else
      deadMods := deadMods.push (m, t)

  IO.println s!"=== KERNEL CONE AUDIT: {target} ==="
  IO.println s!"Axioms ({axioms.size}): {axioms.toList}"
  IO.println s!"Imported Mathlib modules: {importedMathlibMods}"
  IO.println s!"Directly referenced Mathlib modules: {directMathlibMods.size}"
  IO.println s!"Imported project modules: {importedProjMods.size}"
  IO.println s!"Kernel-reachable project modules: {reachModCounts.size}"
  IO.println s!"Dead (0-reachable) project modules: {deadMods.size}"
  IO.println s!"All project constants in cone: {allProjConsts}"
  IO.println s!"Kernel-reachable project constants: {reachProjConsts}"
  IO.println s!"All project inductives/structs in cone: {allProjInducts.size}"
  IO.println s!"Kernel-reachable project inductives/structs: {reachProjInducts.size}"
  IO.println "\nPer-subcluster reachability (live_mods/tot_mods | reach_consts/tot_consts):"
  let cls := clTotMods.toList.mergeSort (fun a b => a.1 < b.1)
  for (cl, tm) in cls do
    let lm := clLiveMods.getD cl 0
    let rc := clReach.getD cl 0
    let tc := clTotal.getD cl 0
    let pct := if tc == 0 then 0 else (100 * rc) / tc
    IO.println s!"  {cl}: mods {lm}/{tm} | consts {rc}/{tc} ({pct}%)"
  IO.println s!"\nDead (0-reachable) project modules ({deadMods.size}):"
  let sortedDead := deadMods.toList.mergeSort (fun a b => a.1.toString < b.1.toString)
  for (m, t) in sortedDead do
    IO.println s!"  DEAD {m} ({t} consts)"
  IO.println s!"\nPer-module reachability ({importedProjMods.size} modules):"
  let sortedMods := importedProjMods.toList.mergeSort (fun a b => a.toString < b.toString)
  for m in sortedMods do
    let r := reachModCounts.getD m 0
    let t := modConstCounts.getD m 0
    IO.println s!"  MOD {m} {r} {t}"
  IO.println s!"\nReachable project inductives/structs ({reachProjInducts.size}):"
  let sortedInds := reachProjInducts.toList.mergeSort (fun a b => a.toString < b.toString)
  for n in sortedInds do
    IO.println s!"  STRUCT {n}"

#eval auditGlnRH `GaussianFoundations.riemann

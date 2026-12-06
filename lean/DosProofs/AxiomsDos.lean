import DosProofs

/-!
Prints, for every theorem of the library `DosProofs`, the axioms it depends on, then the number
of theorems and the list of theorems that use an axiom other than `propext`,
`Classical.choice` and `Quot.sound` (this list must be empty).
-/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let std : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut names : Array Name := #[]
  for (name, ci) in env.constants.toList do
    if let .thmInfo _ := ci then
      if name.isInternalDetail then continue
      match env.getModuleIdxFor? name with
      | some idx =>
        let modName := env.header.moduleNames[idx.toNat]!
        if (`DosProofs).isPrefixOf modName then names := names.push name
      | none => pure ()
  let sorted := names.qsort (fun a b => a.toString < b.toString)
  let mut bad : Array Name := #[]
  for name in sorted do
    let ax ← liftCoreM (Lean.collectAxioms name)
    let axs := ax.qsort (fun a b => a.toString < b.toString)
    logInfo m!"'{name}' depends on axioms: {axs}"
    if axs.any (fun a => !std.contains a) then bad := bad.push name
  logInfo m!"DosProofs: {sorted.size} theorems checked"
  logInfo m!"theorems with nonstandard axioms: {bad}"

-- Layer 9 helper (read-only): for every non-theorem constant defined in a PaperM module, list
-- the PaperM theorems whose STATEMENT (type) mentions it.  Raw output saved in
-- checks/evidence/layer9_raw.tsv (columns: name, module, kind, #theorems, theorems).
import PaperM
import PaperM.Layer9Bridge
open Lean Elab Command in
elab "#paperM_inventory" : command => do
  let env ← getEnv
  let mods := env.header.moduleNames
  let inPaperM (c : Name) : Option Name := do
    let idx ← env.getModuleIdxFor? c
    let m := mods[idx.toNat]!
    if (`PaperM).isPrefixOf m then some m else none
  let mut defs : Array (Name × Name × String) := #[]
  let mut thms : Array (Name × NameSet) := #[]
  for (c, ci) in env.constants.map₁.toList do
    if let some m := inPaperM c then
      if c.isInternal then continue
      match ci with
      | .thmInfo _ => thms := thms.push (c, ci.type.getUsedConstantsAsSet)
      | .defnInfo _ =>
        if !(Lean.Meta.isInstanceCore env c) then defs := defs.push (c, m, "def")
      | .inductInfo _ => defs := defs.push (c, m, "inductive")
      | _ => pure ()
  for (d, m, k) in defs do
    let users := thms.filter (fun (_, s) => s.contains d) |>.map (·.1.toString)
    let sep := ","
    let us := String.intercalate sep users.toList
    logInfo m!"INV\t{d}\t{m}\t{k}\t{users.size}\t{us}"
#paperM_inventory

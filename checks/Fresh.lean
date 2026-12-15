import Lean
import Lean.Replay

open Lean

def progress (message : String) : IO Unit := do
  IO.println s!"[{← IO.monoMsNow}] {message}"
  (← IO.getStdout).flush

def closure (env : Environment) (goal : Name) : IO (Std.HashMap Name ConstantInfo) := do
  let mut todo := #[goal]
  let mut seen : Std.HashMap Name ConstantInfo := {}
  let mut axioms : NameSet := {}
  while !todo.isEmpty do
    let c := todo.back!
    todo := todo.pop
    if seen.contains c then continue
    let some info := env.checked.get.find? c | throw <| IO.userError s!"unknown {c}"
    if info.isUnsafe || info.isPartial then throw <| IO.userError s!"unsupported {c}"
    seen := seen.insert c info
    match info with
    | .axiomInfo _ =>
      unless [`Classical.choice, `propext, `Quot.sound].contains c do
        throw <| IO.userError s!"unexpected axiom {c}"
      axioms := axioms.insert c
    | .inductInfo iv => todo := todo ++ iv.all.toArray
    | .quotInfo _ => todo := todo ++ #[`Eq, `Quot, `Quot.mk, `Quot.lift, `Quot.ind]
    | _ => pure ()
    for dep in info.getUsedConstantsAsSet do
      if !seen.contains dep then todo := todo.push dep
    if seen.size % 25000 == 0 then progress s!"traced {seen.size}"
  progress s!"closed group of {seen.size} constants, axioms {axioms.toList}"
  return seen

def main (args : List String) : IO Unit := do
  let [mod, target] := args | throw <| IO.userError "supply module and theorem"
  initSearchPath (← findSysroot)
  progress s!"reading {mod} for {target}"
  let env ← importModules #[{module := mod.toName}] {}
  let goal := target.toName
  let some (.thmInfo thm) := env.checked.get.find? goal | throw <| IO.userError "target missing"
  let deps ← closure env goal
  let mut groups : Std.HashMap Nat (Std.HashMap Name ConstantInfo) := {}
  for (n, ci) in deps do
    let some i := env.getModuleIdxFor? n | throw <| IO.userError s!"no origin {n}"
    let m := env.header.moduleNames[i.toNat]!
    let k := if Name.isPrefixOf `JSP546 m || Name.isPrefixOf `Erdos672 m then 200000+i.toNat
             else if Name.isPrefixOf `OAI m then 100000+(i.toNat/40)
             else i.toNat/800
    groups := groups.insert k ((groups.getD k {}).insert n ci)
  let mut checked := (← mkEmptyEnvironment 0).toKernelEnv
  let mut total := 0
  for k in groups.keys.toArray.qsort (· < ·) do
    let batch := groups[k]!
    let desc := if k >= 200000 then toString env.header.moduleNames[k-200000]! else toString k
    progress s!"replaying {desc} ({batch.size}) after {total}"
    checked ← checked.replay batch
    total := total + batch.size
  unless total == deps.size do throw <| IO.userError "count mismatch"
  for (n, _) in deps do
    if (checked.find? n).isNone then throw <| IO.userError s!"missing after replay {n}"
  let some (.thmInfo result) := checked.find? goal | throw <| IO.userError "missing theorem"
  unless result.type == thm.type && result.value == thm.value && result.levelParams == thm.levelParams do
    throw <| IO.userError "statement or proof mismatch"
  progress s!"PASS {target} from empty kernel environment with {total} constants"

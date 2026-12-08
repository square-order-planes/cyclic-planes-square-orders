import FormalConjectures.ErdosProblems.SquareOrderPlanes
import FormalConjectures.ErdosProblems.SquareOrderSignRigidity
import FormalConjectures.ErdosProblems.SquareOrderTwoPrimeEquiv
import FormalConjectures.ErdosProblems.SquareOrderPrimeEquiv

open Lean Elab Command

/-!
Audit: enumerate every constant defined in the six overlay modules, record its kind, and
collect the union of axioms used. Flags any declared `axiom`, any use of `sorryAx`,
and any use of `Lean.ofReduceBool` / `Lean.trustCompiler` (native_decide).
-/

#eval show CommandElabM Unit from do
  let env ← getEnv
  let mods := #[`FormalConjectures.ErdosProblems.Scratch329,
                `FormalConjectures.ErdosProblems.ScratchSize4,
                `FormalConjectures.ErdosProblems.SquareOrderPlanes,
                `FormalConjectures.ErdosProblems.SquareOrderSignRigidity,
                `FormalConjectures.ErdosProblems.SquareOrderTwoPrimeEquiv,
                `FormalConjectures.ErdosProblems.SquareOrderPrimeEquiv]
  for modName in mods do
    match env.getModuleIdx? modName with
    | none => logInfo m!"module {modName} not found"
    | some idx =>
      let consts := env.header.moduleData[idx.toNat]!.constNames
      let mut axs : Std.HashSet Name := {}
      let mut nThm : Nat := 0
      let mut nDef : Nat := 0
      let mut nAx : Nat := 0
      let mut nOther : Nat := 0
      let mut bad : Array Name := #[]
      for c in consts do
        match env.find? c with
        | some (.thmInfo _) => nThm := nThm + 1
        | some (.defnInfo _) => nDef := nDef + 1
        | some (.axiomInfo _) => nAx := nAx + 1; bad := bad.push c
        | _ => nOther := nOther + 1
        let used ← liftCoreM (Lean.collectAxioms c)
        for a in used do
          axs := axs.insert a
          if a == ``sorryAx || a == ``Lean.ofReduceBool || a == ``Lean.trustCompiler then
            bad := bad.push c
      logInfo m!"{modName}: {consts.size} constants (theorems {nThm}, defs {nDef}, axioms {nAx}, other {nOther}); union of axioms used: {axs.toList}; flagged: {bad}"

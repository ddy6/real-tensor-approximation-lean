import ATG
import Lean.Util.CollectAxioms

#check ATG.channelTensor
#check ATG.channelRatios
#check ATG.residuals
#check ATG.F_channel_ratios
#check ATG.three_complete
#print axioms ATG.F_channel_ratios
#print axioms ATG.three_complete

example : sSup (ATG.channelRatios (Fin 3) 2) = 6 ∧
    (∀ x ∈ ATG.channelRatios (Fin 3) 2, x < 6) ∧
    sInf (ATG.residuals (Fin 3) 2) = 3 ∧
    (∀ r ∈ ATG.residuals (Fin 3) 2, 3 < r) := by
  obtain ⟨val, _, err, strict, lt⟩ := ATG.three_complete
  exact ⟨(ATG.F_channel_ratios (ι := Fin 3) 2).symm.trans val, lt, err, strict⟩

open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut state : CollectAxioms.State := {}
  let mut modules := 0
  let mut count := 0
  for m in env.header.moduleNames, data in env.header.moduleData do
    if `ATG |>.isPrefixOf m then
      modules := modules + 1
      for n in data.constNames do
        unless (env.checked.get.find? n).isSome do
          throwError "Missing kernel declaration {n}"
        state := ((CollectAxioms.collect n).run env).run state |>.2
        count := count + 1
  unless modules == 109 do
    throwError "Expected 108 ATG proof modules and ATG.lean, found {modules}"
  for a in state.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "Unexpected axiom {a}"
  logInfo m!"Checked {count} declarations in {modules} modules. Axioms {state.axioms}"

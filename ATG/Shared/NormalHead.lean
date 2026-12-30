import ATG.Shared.ResponseBound

/-! The column estimate controls the score for a normalized head. -/
namespace ATG.Shared
open Matrix Head
noncomputable section

private theorem one_output (f : HeadData)
    (val : ∀ (x : Vec) (t : ℝ), f.value x t ≤ q f.W x)
    (form : ∀ x y : Vec, q f.W (f.tx *ᵥ x + f.dx *ᵥ y) - norm2 y ≤
      q (response (f.b^2) f.W) x) (x y : Vec) :
    f.value (f.tx *ᵥ x + f.dx *ᵥ y) (y 2) - norm2 y + (y 2)^2 ≤
      q (response (f.b^2) f.W) x := by
  let z : Vec := ![y 0,y 1,0]
  have hz : f.dx *ᵥ z = f.dx *ᵥ y := by
    ext i
    fin_cases i <;> simp [HeadData.dx, D, mulVec_diagonal, z]
  have hn : norm2 y = norm2 z + (y 2)^2 := by
    simp [norm2, z, dotProduct, Fin.sum_univ_three, sq]
  have h := form x z
  rw [hz] at h
  linarith only [h, hn, val (f.tx *ᵥ x + f.dx *ᵥ y) (y 2)]

theorem normal_head (update : Updated) (col : ColumnInput) (form : ResponseForm)
    (scoreEq : ScoreExpansion) : NormalHead := by
  intro f hf E h hh
  obtain ⟨hw,hc,_,hv⟩ := update f hf
  have ht := response_bound update col f hf h hh
  have hr := form f.a f.b f.W hf.1 hf.2.1 hf.2.2.1 hw hc
  let R := response (f.b^2) f.W
  have hu (i : I) : q R (unit i) = R i i := by simp [q, unit]
  have hs : score ((1-f.P)*cross f.dx E) ≤ 1-f.S.trace+trace R := by
    rw [scoreEq f hf E]
    apply add_le_add_left
    apply Finset.sum_le_sum
    intro i _
    rw [diag_apply, ← hu]
    exact one_output f (fun x => (hv x).1) hr (unit i) (f.dx *ᵥ unit i - Eᵀ i)
  change R.trace ≤ 2+(f.S.trace-q f.S h) at ht
  linarith only [hs,ht]
end
end ATG.Shared

import ATG.Shared.HeadSpec

/-! The trace budget for the rank-one update, including the zero-defect case. -/
namespace ATG.Shared
open Matrix
noncomputable section

private theorem norm2_nonneg {ι : Type} [Fintype ι] (v : ι → ℝ) : 0 ≤ norm2 v :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

private def slice (Y : Grid → ℝ) (j : I) : Vec := fun k => Y (k,j)

private theorem split_norm2 (Y : Grid → ℝ) :
    norm2 Y = norm2 (slice Y 0) + norm2 (slice Y 1) + norm2 (slice Y 2) := by
  unfold norm2 dotProduct
  rw [Fintype.sum_prod_type_right, Fin.sum_univ_three]
  rfl

/-- A row of X accounts for its own squared length in the last slice of XR. -/
private theorem row_bound (X : Basis2) (hX : Xᵀ * X = 1) (j : I) (hj : j = 0 ∨ j = 1) :
    let R := X (j,2)
    norm2 R ≤ 1 ∧ norm2 (slice (X *ᵥ R) j) ≤ norm2 R * (1 - norm2 R) := by
  intro R
  let Y := X *ᵥ R
  have hiso : norm2 Y = norm2 R := by
    unfold Y norm2
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hX, one_mulVec]
  have hlast : norm2 R ^ 2 ≤ norm2 (slice Y 2) := by
    rw [sq]
    exact Finset.single_le_sum (f := fun k => slice Y 2 k * slice Y 2 k)
      (fun k _ => mul_self_nonneg _) (Finset.mem_univ j)
  have hboth : norm2 (slice Y j) + norm2 R ^ 2 ≤ norm2 R := by
    rw [split_norm2] at hiso
    rcases hj with rfl | rfl
    · linarith only [hiso, hlast, norm2_nonneg (slice Y 1)]
    · linarith only [hiso, hlast, norm2_nonneg (slice Y 0)]
  constructor
  · nlinarith only [hboth, norm2_nonneg (slice Y j)]
  · change norm2 (slice Y j) ≤ _
    linarith only [hboth]

/-- Cauchy-Schwarz and the square of the difference of the two cross weights. -/
private theorem weighted_bound (A B : Vec) (a b α β : ℝ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hα' : α ≤ 1) (hβ' : β ≤ 1)
    (hA : norm2 A ≤ α*(1-α)) (hB : norm2 B ≤ β*(1-β)) :
    norm2 (a • A + b • B) ≤ (α+β)*(a^2*(1-α)+b^2*(1-β)) := by
  have hcs : (A ⬝ᵥ B)^2 ≤ norm2 A * norm2 B := by
    simpa only [norm2, dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ A B
  have ha := sub_nonneg.mpr hα'
  have hb := sub_nonneg.mpr hβ'
  have hprod := hcs.trans (mul_le_mul hA hB (norm2_nonneg B) (mul_nonneg hα ha))
  have hcross : 2*a*b*(A ⬝ᵥ B) ≤ α*b^2*(1-β) + β*a^2*(1-α) := by
    apply le_of_sq_le_sq _ (by positivity)
    linear_combination 4*a^2*b^2 * hprod + sq_nonneg (α*b^2*(1-β) - β*a^2*(1-α))
  unfold norm2 at hA hB ⊢
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    dotProduct_comm B A]
  linear_combination a^2 * hA + b^2 * hB + hcross

private theorem trace_split (f : HeadData) (hX : f.Xᵀ * f.X = 1) :
    f.S.trace + norm2 (f.X (0,2)) + norm2 (f.X (1,2)) + norm2 (f.X (2,2)) = 2 := by
  have ht : (f.X * f.Xᵀ).trace = 2 := by
    rw [trace_mul_comm, hX, trace_one]
    norm_num [J]
  rw [← ht]
  simp only [HeadData.S, trace, diag_apply, mul_apply, transpose_apply, HeadData.V, of_apply,
    Fintype.sum_prod_type, norm2, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two,
    show (1 : J).castSucc = (1 : I) from rfl, Fin.castSucc_zero]
  ring

private theorem w_split (f : HeadData) : f.w =
    f.a • slice (f.X *ᵥ f.X (0,2)) 0 + f.b • slice (f.X *ᵥ f.X (1,2)) 1 := by
  funext k
  simp [HeadData.w, HeadData.V, HeadData.m, slice, mulVec, dotProduct, Fintype.sum_prod_type,
    Fin.sum_univ_two, show (1 : J).castSucc = (1 : I) from rfl]
  ring

private theorem delta_split (f : HeadData) (hab : f.a^2 + f.b^2 = 1) :
    f.delta = f.a^2 * (1 - norm2 (f.X (0,2))) + f.b^2 * (1 - norm2 (f.X (1,2))) := by
  simp [HeadData.delta, HeadData.m, norm2, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
    show (1 : J).castSucc = (1 : I) from rfl]
  linear_combination -hab

theorem trace_input : TraceInput := by
  intro f hf
  obtain ⟨_, _, hab, hX, _⟩ := hf
  obtain ⟨hr, hA⟩ := row_bound f.X hX 0 (.inl rfl)
  obtain ⟨hl, hB⟩ := row_bound f.X hX 1 (.inr rfl)
  have hR := norm2_nonneg (f.X (0,2))
  have hL := norm2_nonneg (f.X (1,2))
  have hd : 0 ≤ f.delta := by
    rw [delta_split f hab]
    exact add_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hr))
      (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hl))
  have ht : norm2 (f.X (0,2)) + norm2 (f.X (1,2)) ≤ 2 - f.S.trace := by
    linarith only [trace_split f hX, norm2_nonneg (f.X (2,2))]
  refine ⟨hd, ?_, by linarith only [ht, hR, hL]⟩
  apply le_trans _ (mul_le_mul_of_nonneg_right ht hd)
  rw [w_split, delta_split f hab]
  exact weighted_bound _ _ _ _ _ _ hR hL hr hl hA hB

end
end ATG.Shared

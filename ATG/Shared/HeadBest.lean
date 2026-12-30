import ATG.Shared.StrictSpec

/-! At trace equality the head score has a unique maximizing second factor. -/
namespace ATG.Shared
open Matrix Head

open private value_expand from ATG.Shared.Updated in
/-- On the third axis, completing the square leaves a single scalar residual. -/
private theorem thin_value (f : HeadData) (ht : f.Thin) (hw : f.W.trace = 2)
    (hd : 0 < f.delta) :
    ∃ γ : ℝ, f.delta * γ = -f.w 2 ∧
      ∀ (x : Vec) (t : ℝ), f.value x t = 2 * (x 2)^2 - f.delta * (t + γ*x 2)^2 := by
  have hv (k : I) (hk : k ≠ 2) : f.V k = 0 := by
    funext ij
    exact ht ij.1 k ij.2.castSucc hk (Fin.castSucc_ne_last _)
  have hw₀ : f.w 0 = 0 := by
    change f.V 0 ⬝ᵥ f.m = 0
    rw [hv 0 (by decide), zero_dotProduct]
  have hw₁ : f.w 1 = 0 := by
    change f.V 1 ⬝ᵥ f.m = 0
    rw [hv 1 (by decide), zero_dotProduct]
  have hs (x : Vec) : q f.S x = f.S.trace * (x 2)^2 := by
    have hS (i j : I) : f.S i j = f.V i ⬝ᵥ f.V j := rfl
    simp [q, trace, mulVec, dotProduct, Fin.sum_univ_three, hS,
      hv 0 (by decide), hv 1 (by decide)]
    ring
  have hdot (x : Vec) : x ⬝ᵥ f.w = x 2 * f.w 2 := by
    simp [dotProduct, Fin.sum_univ_three, hw₀, hw₁]
  let γ := -(f.delta⁻¹ * f.w 2)
  have hγ : f.delta * γ = -f.w 2 := by
    unfold γ
    rw [mul_neg, mul_inv_cancel_left₀ hd.ne']
  rw [HeadData.W, trace_add, trace_smul, trace_vecMulVec, smul_eq_mul, hdot] at hw
  have hsum : f.S.trace + f.delta * γ^2 = 2 := by
    rw [sq, ← mul_assoc f.delta, hγ]
    unfold γ
    linear_combination hw
  refine ⟨γ, hγ, ?_⟩
  intro x t
  rw [value_expand, hs, hdot]
  linear_combination (x 2)^2 * hsum + 2*t*x 2 * hγ

private def headGap (δ γ u : ℝ) (y : Vec) :=
  (y 0)^2 + (y 1)^2 + δ * (y 2 + γ*u)^2

theorem head_best : HeadBest := by
  intro f E h hf ht hl hd hb
  obtain ⟨γ, hγ, hv⟩ := thin_value f ht hl.2 hd
  let y (i : I) := f.dx *ᵥ unit i - Eᵀ i
  have col (i : I) :
      f.value (f.tx *ᵥ unit i + f.dx *ᵥ y i) (y i 2) - norm2 (y i) + (y i 2)^2 =
      2 * (unit i 2)^2 - headGap f.delta γ (unit i 2) (y i) := by
    have hx : (f.tx *ᵥ unit i + f.dx *ᵥ y i) 2 = unit i 2 := by
      simp [HeadData.tx, HeadData.dx, weight, D, sub_mulVec, mulVec_diagonal]
    rw [hv, hx]
    simp only [norm2, dotProduct, Fin.sum_univ_three, headGap]
    ring
  have hz : ∑ i : I, headGap f.delta γ (unit i 2) (y i) = 0 := by
    unfold HeadData.Best at hb
    rw [score_expansion f hf E] at hb
    change 1 - f.S.trace +
      (∑ i : I, (f.value (f.tx *ᵥ unit i + f.dx *ᵥ y i) (y i 2) - norm2 (y i) +
        (y i 2)^2)) + q f.S h = 3 at hb
    simp_rw [col] at hb
    have hu : ∑ i : I, 2 * (unit i 2)^2 = 2 := by
      simp [unit, Fin.sum_univ_three]
    rw [Finset.sum_sub_distrib, hu, ← sub_eq_zero.mp hl.1] at hb
    linarith only [hb]
  have hn (i : I) (_ : i ∈ Finset.univ) : 0 ≤ headGap f.delta γ (unit i 2) (y i) :=
    add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (mul_nonneg hd.le (sq_nonneg _))
  refine ⟨γ, ?_, hγ⟩
  ext k i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg hn).mp hz i (Finset.mem_univ i)
  obtain ⟨h01, h2⟩ := (add_eq_zero_iff_of_nonneg
    (add_nonneg (sq_nonneg _) (sq_nonneg _)) (mul_nonneg hd.le (sq_nonneg _))).mp hi
  obtain ⟨h0, h1⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp h01
  have h0' := sub_eq_zero.mp (sq_eq_zero_iff.mp h0)
  have h1' := sub_eq_zero.mp (sq_eq_zero_iff.mp h1)
  have h2' := sq_eq_zero_iff.mp ((mul_eq_zero.mp h2).resolve_left hd.ne')
  fin_cases k
  · fin_cases i <;> simpa [HeadData.dx, D, unit] using h0'.symm
  · fin_cases i <;> simpa [HeadData.dx, D, unit] using h1'.symm
  · fin_cases i <;> simp [y, HeadData.dx, D, unit] at h2' ⊢ <;> linarith only [h2']

end ATG.Shared

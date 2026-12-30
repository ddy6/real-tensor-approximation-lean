import ATG.Shared.StrictSpec

/-! Vanishing projection loss and a saturated trace determine the missed axis. -/
namespace ATG.Shared
open Matrix Head

/-- The loss is the sum of squared distances of the columns of V from the line ℝh. -/
private theorem rows_of_zero_loss (f : HeadData) (h : Vec) (hh : norm2 h = 1)
    (hl : f.loss h = 0) : ∀ k : I, f.V k = h k • (f.Vᵀ *ᵥ h) := by
  let r (i : Four) := f.Vᵀ i - (f.Vᵀ i ⬝ᵥ h) • h
  have dist (i : Four) :
      norm2 (r i) = norm2 (f.Vᵀ i) - (f.Vᵀ i ⬝ᵥ h) * (f.Vᵀ i ⬝ᵥ h) := by
    unfold norm2 at hh ⊢
    simp only [r, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, dotProduct_comm h (f.Vᵀ i), hh]
    ring
  have hz : ∑ i : Four, norm2 (r i) = 0 := by
    simp_rw [dist]
    rw [Finset.sum_sub_distrib]
    unfold HeadData.loss q HeadData.S at hl
    rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, trace_mul_comm] at hl
    exact hl
  have hn (i : Four) (_ : i ∈ Finset.univ) : 0 ≤ norm2 (r i) := by
    unfold norm2 dotProduct
    exact Finset.sum_nonneg fun k _ => mul_self_nonneg (r i k)
  intro k
  funext i
  have hr : r i = 0 := dotProduct_self_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg hn).mp hz i (Finset.mem_univ i))
  exact (congrFun (sub_eq_zero.mp hr) k).trans (mul_comm _ _)

/-- Both terms in the updated matrix are supported on the same line. -/
private theorem axis_value (f : HeadData) (h : Vec) (hl : f.Level h)
    (hv : ∀ k : I, f.V k = h k • (f.Vᵀ *ᵥ h)) : q f.W h = 2 := by
  have hw : f.w = (h ⬝ᵥ f.w) • h := by
    rw [HeadData.w, dotProduct_mulVec, ← mulVec_transpose]
    funext k
    change f.V k ⬝ᵥ f.m = ((f.Vᵀ *ᵥ h) ⬝ᵥ f.m) * h k
    rw [hv, smul_dotProduct, smul_eq_mul, mul_comm]
  have hw' : f.w ⬝ᵥ f.w = (h ⬝ᵥ f.w) * (h ⬝ᵥ f.w) := by
    conv_lhs => lhs; rw [hw]
    rw [smul_dotProduct, smul_eq_mul]
  have hs : f.S.trace = q f.S h := sub_eq_zero.mp hl.1
  rw [← hl.2, HeadData.W, trace_add, trace_smul, trace_vecMulVec, hs, hw']
  unfold q
  rw [add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul,
    dotProduct_mulVec h (vecMulVec f.w f.w), vecMul_vecMulVec, smul_dotProduct,
    dotProduct_comm f.w h]
  simp only [smul_eq_mul]

theorem axis_bound : AxisBound := by
  intro f h hf hh hl
  have hv := rows_of_zero_loss f h hh hl.1
  have hc : q f.W h ≤ q (cap (f.b^2)) h := by
    simpa only [q, star_trivial, sub_mulVec, dotProduct_sub, sub_nonneg] using
      (shared_update f hf).2.1.2 h
  rw [axis_value f h hl hv] at hc
  have he : (f.a*h 0)^2 + (f.b*h 1)^2 ≤ 0 := by
    simp [q, cap, weight, two_smul, norm2, dotProduct, mulVec, Fin.sum_univ_three] at hc hh
    linear_combination hc + 2 * hh + (h 0)^2 * hf.2.2.1
  have ha := hf.1.trans_le hf.2.1
  obtain ⟨hx, hy⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp
    (he.antisymm (add_nonneg (sq_nonneg _) (sq_nonneg _)))
  have h₀ := (mul_eq_zero.mp (sq_eq_zero_iff.mp hx)).resolve_left ha.ne'
  have h₁ := (mul_eq_zero.mp (sq_eq_zero_iff.mp hy)).resolve_left hf.1.ne'
  refine ⟨h₀, h₁, ?_⟩
  intro i k j hk hj
  have hk' : h k = 0 := by fin_cases k <;> first | exact h₀ | exact h₁ | exact (hk rfl).elim
  obtain ⟨l, rfl⟩ := Fin.eq_castSucc_of_ne_last (n := 2) hj
  change f.V k (i,l) = 0
  rw [hv, hk', zero_smul, Pi.zero_apply]

end ATG.Shared

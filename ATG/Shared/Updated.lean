import ATG.Shared.HeadSpec

/-! The rank-one update realizes the maximum over the last-column scalar. -/
namespace ATG.Shared
open Matrix Head
noncomputable section

private theorem value_expand (f : HeadData) (x : Vec) (t : ℝ) :
    f.value x t = q f.S x + 2*t*(x ⬝ᵥ f.w) - f.delta*t^2 := by
  have hs : q f.S x = norm2 (f.Vᵀ *ᵥ x) := by
    rw [q, HeadData.S, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, norm2]
  have hw : x ⬝ᵥ f.w = (f.Vᵀ *ᵥ x) ⬝ᵥ f.m := by
    rw [HeadData.w, dotProduct_mulVec, ← mulVec_transpose]
  rw [hs, hw, HeadData.value, HeadData.delta]
  simp only [norm2, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, dotProduct_comm f.m (f.Vᵀ *ᵥ x)]
  ring

private theorem update_expand (f : HeadData) (x : Vec) :
    q f.W x = q f.S x + f.delta⁻¹ * (x ⬝ᵥ f.w)^2 := by
  unfold q HeadData.W
  rw [add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul,
    dotProduct_mulVec x (vecMulVec f.w f.w), vecMul_vecMulVec, smul_dotProduct,
    dotProduct_comm f.w x, smul_eq_mul, smul_eq_mul, sq]

/-- The trace budget forces the linear coefficient to vanish at zero defect.
Thus the same square completion works with the total inverse in both cases. -/
private theorem value_max (f : HeadData) (hd : 0 ≤ f.delta)
    (hw : norm2 f.w ≤ (2-f.S.trace)*f.delta) (x : Vec) :
    (∀ t : ℝ, f.value x t ≤ q f.W x) ∧ ∃ t : ℝ, f.value x t = q f.W x := by
  let u := f.delta⁻¹ * (x ⬝ᵥ f.w)
  have hu : f.delta * u = x ⬝ᵥ f.w := by
    rcases hd.eq_or_lt with h | h
    · rw [← h, mul_zero] at hw
      have hw0 : f.w = 0 := dotProduct_self_eq_zero.mp
        (le_antisymm hw (Finset.sum_nonneg fun _ _ => mul_self_nonneg _))
      rw [← h, zero_mul, hw0, dotProduct_zero]
    · exact mul_inv_cancel_left₀ h.ne' _
  have gap (t : ℝ) : q f.W x - f.value x t = f.delta * (t-u)^2 := by
    rw [update_expand, value_expand]
    unfold u at hu ⊢
    linear_combination (2*t-f.delta⁻¹*(x ⬝ᵥ f.w)) * hu
  constructor
  · intro t
    exact sub_nonneg.mp ((gap t).symm ▸ mul_nonneg hd (sq_nonneg (t-u)))
  · refine ⟨u, Eq.symm (sub_eq_zero.mp ?_)⟩
    rw [gap, sub_self, sq, zero_mul, mul_zero]

theorem updated (tr : TraceInput) (capIn : CapInput) : Updated := by
  intro f hf
  obtain ⟨hd, hw, ht⟩ := tr f hf
  have hs : f.S.PosSemidef := by
    simpa only [HeadData.S, conjTranspose_eq_transpose_of_trivial] using
      posSemidef_self_mul_conjTranspose f.V
  have hr : (vecMulVec f.w f.w).PosSemidef := by
    simpa using posSemidef_vecMulVec_self_star f.w
  have hW : f.W.PosSemidef := hs.add (hr.smul (inv_nonneg.mpr hd))
  refine ⟨hW, ?_, ?_, value_max f hd hw⟩
  · have hc : (cap (f.b^2)).IsHermitian := by
      simp [IsHermitian, cap, weight, two_smul]
    refine ⟨hc.sub hW.1, fun x => ?_⟩
    obtain ⟨t, he⟩ := (value_max f hd hw x).2
    simpa only [star_trivial, sub_mulVec, dotProduct_sub, sub_nonneg, q] using
      he.symm.trans_le (capIn f hf x t)
  · rw [HeadData.W, trace_add, trace_smul, trace_vecMulVec, smul_eq_mul]
    rcases hd.eq_or_lt with h | h
    · simpa only [← h, _root_.inv_zero, zero_mul, add_zero] using ht
    · rw [← le_sub_iff_add_le', inv_mul_le_iff₀ h, mul_comm f.delta]
      exact hw

end
end ATG.Shared

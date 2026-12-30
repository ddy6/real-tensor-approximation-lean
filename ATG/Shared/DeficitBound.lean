import ATG.Shared.StrictSpec

/-! Equality in the trace budget rules out both extreme deficits and
forces the unused corner of the orthonormal frame to vanish. -/
namespace ATG.Shared
open Matrix
noncomputable section

private theorem strict_weights {a b x y : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a+b = 1) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : 0 < x+y) :
    0 < a*x+b*y ∧ a*x+b*y < x+y := by
  have pos {p q : ℝ} (hp : 0 < p) (hq : 0 < q) : 0 < p*x+q*y := by
    rcases hx.eq_or_lt with h | h
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hp.le hx) (mul_pos hq (by linarith))
    · exact add_pos_of_pos_of_nonneg (mul_pos hp h) (mul_nonneg hq.le hy)
  exact ⟨pos ha hb, by linear_combination pos hb ha + (x+y) * hab⟩

private theorem trace_pos (f : HeadData) (hW : f.W.trace = 2) : 0 < f.S.trace := by
  have hs : 0 ≤ f.S.trace := by
    simpa only [HeadData.S, conjTranspose_eq_transpose_of_trivial] using
      (posSemidef_self_mul_conjTranspose f.V).trace_nonneg
  refine hs.lt_of_ne fun he => ?_
  have hv : f.V = 0 := by
    apply trace_mul_conjTranspose_self_eq_zero_iff.mp
    rw [conjTranspose_eq_transpose_of_trivial]
    exact he.symm
  norm_num [HeadData.W, HeadData.S, HeadData.w, hv] at hW

-- Reuse the intermediate trace estimates before dropping the unused corner term.
open private norm2_nonneg row_bound trace_split delta_split w_split weighted_bound from ATG.Shared.TraceInput in
theorem deficit_bound : DeficitBound := by
  intro f hf hW
  obtain ⟨hb, hba, hab, hX, _⟩ := hf
  obtain ⟨hr, hA⟩ := row_bound f.X hX 0 (.inl rfl)
  obtain ⟨hl, hB⟩ := row_bound f.X hX 1 (.inr rfl)
  have ht := trace_split f hX
  have hz := norm2_nonneg (f.X (2,2))
  have hpos := trace_pos f hW
  have hd : 0 < f.delta ∧ f.delta < (1-norm2 (f.X (0,2))) + (1-norm2 (f.X (1,2))) := by
    rw [delta_split f hab]
    exact strict_weights (sq_pos_of_pos (hb.trans_le hba)) (sq_pos_of_pos hb) hab
      (sub_nonneg.mpr hr) (sub_nonneg.mpr hl) (by linarith only [ht, hz, hpos])
  have hw : norm2 f.w ≤ (norm2 (f.X (0,2)) + norm2 (f.X (1,2))) * f.delta := by
    rw [w_split, delta_split f hab]
    exact weighted_bound _ _ _ _ _ _ (norm2_nonneg _) (norm2_nonneg _) hr hl hA hB
  rw [HeadData.W, trace_add, trace_smul, trace_vecMulVec, smul_eq_mul] at hW
  have hbudget : f.delta⁻¹ * norm2 f.w ≤ norm2 (f.X (0,2)) + norm2 (f.X (1,2)) := by
    rw [inv_mul_le_iff₀ hd.1, mul_comm f.delta]
    exact hw
  change f.S.trace + f.delta⁻¹ * norm2 f.w = 2 at hW
  have hzero : norm2 (f.X (2,2)) = 0 := by linarith only [ht, hz, hW, hbudget]
  have hrow : f.X (2,2) = 0 := dotProduct_self_eq_zero.mp hzero
  exact ⟨hd.1, by linarith only [ht, hzero, hd.2], fun i => congrFun hrow i⟩

end
end ATG.Shared

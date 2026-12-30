import ATG.EscapeRect

/-! A quantitative escape estimate. If one normalized product exceeds
d⁻³, the score is at most 6 + 900d, for 0 < d ≤ 1/100. -/
namespace ATG.Escape
open Matrix Finset SmallCoordinates LogFree
noncomputable section

variable {f : Frame Grid} (z : Factors f)

include z in
theorem weights : Weights (fun a => |f.V a a|) := by
  refine weights_of_products (A := fun a => z.W a.1 a.2)
    (B := fun a => z.U a.2 a.1) ?_ (row_sq (Matrix.mul_eq_one_comm.mp z.hW))
    (col_sq z.hU) (col_sq z.hW) (row_sq (Matrix.mul_eq_one_comm.mp z.hU))
  intro a
  rw [z.hv]
  rfl

include z in
theorem single_gain {a : Grid} {d : ℝ} (hd : 0 < d)
    (hsmall : ∀ b : Grid, b.1 ≠ a.1 → b.2 ≠ a.2 → f.t b ≤ d) :
    2*f.gain ≤ 2+18*d := by
  let w := fun b => |f.V b b|
  have hw : Weights w := weights z
  have h₁ : ∑ b : Grid, (if b.1 = a.1 then w b else 0) ≤ 1 := by
    rw [Fintype.sum_prod_type, sum_comm]
    simpa using hw.row a.1
  have h₂ : ∑ b : Grid, (if b.2 = a.2 then w b else 0) ≤ 1 := by
    rw [Fintype.sum_prod_type]
    simpa using hw.col a.2
  have h (b : Grid) : 2 * (f.k b * w b) ≤
      (if b.1 = a.1 then w b else 0) + (if b.2 = a.2 then w b else 0) + 2*d := by
    have hk : 2*f.k b ≤ 1 := by
      rw [Frame.k, ← mul_div_assoc, div_le_iff₀ (by positivity)]
      linarith only [sq_nonneg (f.t b - 1)]
    have hw0 := hw.nonneg b
    have hl := mul_le_mul_of_nonneg_right hk hw0
    by_cases hx : b.1 = a.1
    · rw [if_pos hx]
      split <;> linarith only [hl, hw0, hd]
    by_cases hy : b.2 = a.2
    · rw [if_neg hx, if_pos hy]
      linarith only [hl, hd]
    rw [if_neg hx, if_neg hy, zero_add, zero_add]
    have hw' : w b ≤ 1 := by
      have hs := single_le_sum (s := univ) (f := fun j => w (b.1,j))
        (fun j _ => hw.nonneg _) (mem_univ b.2)
      exact hs.trans (hw.row b.1)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact (mul_le_of_le_one_right (f.kpos b) hw').trans
      ((div_le_self (f.pos b) (by nlinarith only [sq_nonneg (f.t b)])).trans
        (hsmall b hx hy))
  unfold Frame.gain
  rw [mul_sum]
  refine le_trans (sum_le_sum (fun b _ => h b)) ?_
  rw [sum_add_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
  norm_num [Grid,I] at *
  linarith only [h₁,h₂]

include z in
theorem frame_escape (hf : trace f.P = 2) {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1/100)
    {a : Grid} (ha : 1 ≤ d^3 * f.t a) :
    2*trace f.P + 2*trace f.N - energy f.Δ ≤ 6+900*d := by
  have ht : 1 ≤ d*f.t a := by
    have hd2 : d^2 ≤ 1 := by nlinarith
    have h₀ := mul_le_mul_of_nonneg_right hd2 (mul_nonneg hd.le (f.pos a))
    linarith only [h₀,ha]
  by_cases hg : 4 ≤ ∑ b, g f b
  · by_cases hbig : ∃ b : Grid, a ≠ b ∧ 1 ≤ d*f.t b ∧ (a.1 = b.1 ∨ a.2 = b.2)
    · obtain ⟨b, hab, hb, he⟩ := hbig
      rw [gain_eq, hf]
      linarith only [two_large z hf hg hab hd hd' ht hb he]
    have hsmall : ∀ b : Grid, b.1 ≠ a.1 → b.2 ≠ a.2 → f.t b ≤ d := by
      intro b hi hj
      have h₁ : d*f.t (b.1,a.2) ≤ 1 := by
        by_contra! hb
        exact hbig ⟨(b.1,a.2), fun h => hi (show (b.1,a.2).1 = a.1 from congrArg Prod.fst h.symm), hb.le, .inr rfl⟩
      have h₂ : d*f.t (a.1,b.2) ≤ 1 := by
        by_contra! hb
        exact hbig ⟨(a.1,b.2), fun h => hj (show (a.1,b.2).2 = a.2 from congrArg Prod.snd h.symm), hb.le, .inl rfl⟩
      have h₃ := mul_le_mul h₁ h₂ (mul_nonneg hd.le (f.pos _)) zero_le_one
      have he : d*f.t (b.1,a.2)*(d*f.t (a.1,b.2)) = d^2*f.t a*f.t b := by
        simp only [z.ht]; ring
      rw [he] at h₃
      linarith only [mul_le_mul_of_nonneg_left h₃ hd.le,
        mul_le_mul_of_nonneg_right ha (f.pos b)]
    linarith only [hf, f.trace_le_gain, single_gain z hd hsmall, energy_nonneg f.Δ, hd]
  · rw [gain_eq]
    linarith only [hf,hg,hd]

end
end ATG.Escape

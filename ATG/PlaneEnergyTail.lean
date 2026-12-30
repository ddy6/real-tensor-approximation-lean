import ATG.PlaneEnergyCore

/-! Control the components of c²x and c²y outside the supporting plane. -/
namespace ATG.PTest.Energy
open Matrix Finset
noncomputable section

private def tail (c x : Vec) := twice c x - N c x • x

private theorem twice_dot (c x y : Vec) :
    x ⬝ᵥ twice c y = pad c x ⬝ᵥ pad c y := by
  unfold twice pad
  rw [dot_adj, diagonal_transpose]

private theorem twice_dot' (c x y : Vec) :
    twice c x ⬝ᵥ y = pad c x ⬝ᵥ pad c y := by
  rw [dotProduct_comm, twice_dot, dotProduct_comm]

private theorem tail_sq (c x : Vec) (hx : x ⬝ᵥ x = 1) :
    tail c x ⬝ᵥ tail c x = twice c x ⬝ᵥ twice c x - (N c x)^2 := by
  simp only [tail, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    twice_dot, twice_dot', smul_eq_mul, hx]
  unfold N pad
  ring

private theorem tail_cross (c x y : Vec) (hxy : x ⬝ᵥ y = 0)
    (hcx : pad c x ⬝ᵥ pad c y = 0) :
    tail c y ⬝ᵥ tail c x = twice c y ⬝ᵥ twice c x := by
  simp only [tail, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    twice_dot, twice_dot', smul_eq_mul, dotProduct_comm y x,
    dotProduct_comm (pad c y) (pad c x), hxy, hcx, mul_zero, sub_zero]

private theorem cs (x y : Vec) :
    (x ⬝ᵥ y)^2 ≤ (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
  simpa only [dotProduct, sq] using sum_mul_sq_le_sq_mul_sq univ x y

private theorem cross_sq (r t A B g : ℝ) (x y u v : Vec)
    (hr : r = x ⬝ᵥ x) (ht : t = y ⬝ᵥ y)
    (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hh : (u ⬝ᵥ v)^2 / ((u ⬝ᵥ u) * (v ⬝ᵥ v)) * g^2 ≤ A * B) :
    2*g*((x ⬝ᵥ y)*(u ⬝ᵥ v)) ≤ A*r*(u ⬝ᵥ u) + B*t*(v ⬝ᵥ v) := by
  have hu := dot_nonneg u
  have hv := dot_nonneg v
  have hi : (u ⬝ᵥ v)^2 = (u ⬝ᵥ v)^2 / ((u ⬝ᵥ u)*(v ⬝ᵥ v)) * ((u ⬝ᵥ u)*(v ⬝ᵥ v)) := by
    by_cases h : (u ⬝ᵥ u)*(v ⬝ᵥ v) = 0
    · rw [h, mul_zero]
      exact le_antisymm ((cs u v).trans_eq h) (sq_nonneg _)
    · exact (div_mul_cancel₀ _ h).symm
  have hw : (u ⬝ᵥ v)^2 * g^2 ≤ A * B * ((u ⬝ᵥ u)*(v ⬝ᵥ v)) := by
    rw [hi, mul_right_comm]
    exact mul_le_mul_of_nonneg_right hh (mul_nonneg hu hv)
  have hx : 0 ≤ r := hr.symm ▸ dot_nonneg x
  have hy : 0 ≤ t := ht.symm ▸ dot_nonneg y
  have hc : (x ⬝ᵥ y)^2 ≤ r*t := by rw [hr,ht]; exact cs x y
  have hprod := mul_le_mul hc hw (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (mul_nonneg hx hy)
  have hpos := add_nonneg (mul_nonneg (mul_nonneg ha hx) hu) (mul_nonneg (mul_nonneg hb hy) hv)
  apply le_of_sq_le_sq _ hpos
  linarith only [hprod, sq_nonneg (A*r*(u ⬝ᵥ u) - B*t*(v ⬝ᵥ v))]

theorem dual_tail (f : Frame Grid) (c e x y : Vec) (U : Mat)
    (ht : ∀ a, f.t a = c a.1 * e a.2)
    (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) (hxy : x ⬝ᵥ y = 0)
    (hcx : pad c x ⬝ᵥ pad c y = 0) (b a d : ℝ)
    (ha : 0 < a) (ha' : a < 1) (hd : 0 < d) (hd' : d < 1)
    (hh : rho e U x y * (a+d-a*d)^2 ≤ Angle.b a * Angle.b d) :
    b^2 * (Angle.b a * ((N c y)^2 * N e (U *ᵥ x)) +
           Angle.b d * ((N c x)^2 * N e (U *ᵥ y))) ≤
      dual (f.Y *ᵥ (b • (probe c U x y - probe c U y x)))
        (f.Y *ᵥ mixed b a d (probe c U x y) (probe c U y x)) := by
  have hc := cross_sq _ _ (Angle.b a) (Angle.b d) (a+d-a*d)
    (tail c y) (tail c x) (pad e (U *ᵥ x)) (pad e (U *ᵥ y)) rfl rfl
    (by unfold Angle.b; nlinarith only [ha,ha',mul_lt_mul_of_pos_left ha' ha])
    (by unfold Angle.b; nlinarith only [hd,hd',mul_lt_mul_of_pos_left hd' hd]) hh
  rw [tail_sq c y hy, tail_sq c x hx, tail_cross c x y hxy hcx] at hc
  rw [mixed_Y, mulVec_smul, mulVec_sub, dual_terms]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg b)
  simp only [probe, frame_D_outer f c e _ _ ht, outer_dot]
  unfold N pad at *
  unfold twice at hc
  unfold pad at hc
  linarith only [hc]

end
end ATG.PTest.Energy

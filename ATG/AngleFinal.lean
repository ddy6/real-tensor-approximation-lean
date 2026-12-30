import ATG.AngleCells

/-! The open right endpoint and the uniform 0.8493 loss certificate. -/
namespace ATG.Angle
noncomputable section

variable {r p q x y ρ δ L : ℝ}

private theorem tail_cost (hl : 47/50 ≤ r) (hu : r < 1) :
    cost (1/4) (7/8) r ≤ cost (1/4) (7/8) (47/50) := by
  have hm := den_mono (k := 7/8) (bpos (a := 1/4) (by norm_num) (by norm_num))
    (by norm_num : (0:ℝ) ≤ 47/50) hl
  have hp : 0 < den (1/4) (7/8) (47/50) := by norm_num [den,b]
  unfold cost
  apply div_le_div₀ (by norm_num) _ hp hm
  exact mul_le_mul (pow_le_pow_left₀ (by linarith) (by linarith) 2)
    (sub_le_sub_left hl 1) (by linarith) (by positivity)

theorem tail (h : Data r p q x y ρ δ L) (hl : 47/50 ≤ r) : target ≤ δ+L := by
  have hu := h.lt
  have hx : good (1/4) (7/8) r := good_between
    (l := 47/50) (u := 1) (by norm_num [good,den,b]) (by norm_num [good,den,b])
    (by norm_num) hl hu.le
  have hy : good (1/4) (1/4*(1-r)) (1-r) := by
    refine ⟨by norm_num,by norm_num,le_rfl,?_⟩
    have he : den (1/4) (1/4*(1-r)) (1-r) = (1-r)^2*((7-r)/16) := by
      unfold den b; ring
    rw [he]
    exact mul_pos (sq_pos_of_pos (by linarith)) (by linarith)
  apply le_trans _ (combine h hx hy (common h _))
  have hzero : cost (1/4) (1/4*(1-r)) (1-r) = 0 := by simp [cost]
  have hcost := (mul_le_of_le_one_right (cost_nonneg hx hu.le)
    ((div_le_one h.pos).mpr h.xx)).trans (tail_cost hl hu)
  unfold test
  rw [hzero]
  rw [show cost (1/4) (7/8) (47/50) = 49152/681275 by norm_num [cost,den,b]] at hcost
  unfold target base b
  have hs : (1-r)^2 ≤ (3/50)^2 := pow_le_pow_left₀ (by linarith) (by linarith) _

  linarith only [hcost,hs,hu]

theorem certified (h : Data r p q x y ρ δ L) : target ≤ δ+L := by
  rcases le_total r (47/50) with hr|hr
  · apply cover_main h
    · norm_num
      linarith only [h.half]
    · norm_num
      linarith only [hr]
  · exact tail h hr

end
end ATG.Angle

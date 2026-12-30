import ATG.Shared.PlaneSpec

/-! Passing from bounds on individual rows to the trace on a two-plane. -/
namespace ATG.Shared

/-- The second block is a contraction of the first in its last coordinate. -/
theorem all_rows : AllRows := by
  intro f r hf hr hu X
  have hb := hf.1
  have hba := hf.2.1
  have ha := hb.trans_le hba
  have hscale : (f.b/f.a*X 6)^2 ≤ (X 6)^2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _)
      (pow_le_one₀ (by positivity) ((div_le_one ha).mpr hba))
  have hmul (m : ℝ) : f.a*m*(f.b/f.a*X 6) = f.b*m*X 6 := by
    field_simp
  have heq : f.block f.a (f.b*X 1) (X 2) (X 4) (f.b/f.a*X 6) =
      f.block f.b (f.b*X 1) (X 2) (X 4) (X 6) := by
    simp only [Data.block, Data.out1, Data.out2, hmul]
  have h₁ := hu (X 0) (f.a*X 1) (X 3) (X 5)
  have h₂ := hu (f.b*X 1) (X 2) (X 4) (f.b/f.a*X 6)
  rw [heq] at h₂
  refine (add_le_add h₁ h₂).trans ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ hr
  unfold size
  have hp := congrArg (fun t : ℝ => t*(X 1)^2) hf.2.2.1
  dsimp only at hp
  linarith only [hp, hscale, sq_nonneg (X 7)]

private theorem unit_kernel (x y : ℝ) :
    ∃ c d : ℝ, c^2+d^2 = 1 ∧ c*x+d*y = 0 := by
  by_cases hx : x = 0
  · exact ⟨1, 0, by norm_num, by simp [hx]⟩
  have hp : 0 < x^2+y^2 := by positivity
  refine ⟨y/Real.sqrt (x^2+y^2), -x/Real.sqrt (x^2+y^2), ?_, by ring⟩
  rw [div_pow, div_pow, neg_sq, ← add_div, Real.sq_sqrt hp.le, add_comm (y^2),
    div_self hp.ne']

set_option maxHeartbeats 800000 in
private theorem block_rotate (f : Data) (s c d : ℝ) (hcd : c^2+d^2 = 1)
    (x i j w y k l t : ℝ) :
    f.block s (c*x+d*y) (c*i+d*k) (c*j+d*l) (c*w+d*t) +
      f.block s (-d*x+c*y) (-d*i+c*k) (-d*j+c*l) (-d*w+c*t) =
      f.block s x i j w + f.block s y k l t := by
  calc
    _ = (c^2+d^2)*(f.block s x i j w + f.block s y k l t) := by
      unfold Data.block Data.out1 Data.out2
      ring
    _ = _ := by rw [hcd, one_mul]

private theorem qual_rotate (f : Data) (X Y : Row) (c d : ℝ) (hcd : c^2+d^2 = 1) :
    f.qual (fun i => c*X i+d*Y i) + f.qual (fun i => -d*X i+c*Y i) =
      f.qual X + f.qual Y := by
  have scale (a c d x y : ℝ) : a*(c*x+d*y) = c*(a*x)+d*(a*y) := by ring
  simp only [Data.qual, scale]
  rw [add_add_add_comm, block_rotate f f.a c d hcd, block_rotate f f.b c d hcd,
    add_add_add_comm]

/-- Rotate the orthonormal pair so one row lies in the kernel of the selected output. -/
theorem plane_bound (top : TopBound) (other : OtherRow) : PlaneBound := by
  intro f X Y hf hpair
  obtain ⟨r, hr, hu, htop⟩ := top f hf
  have hrow := all_rows f r hf hr hu
  rcases le_or_gt (2*r) f.C with hsmall | hlarge
  · have hX : size X = 1 := by simpa using hpair 1 0
    have hY : size Y = 1 := by simpa using hpair 0 1
    have hsum := add_le_add (hrow X) (hrow Y)
    rw [hX, hY] at hsum
    linarith only [hsum, hsmall]
  obtain ⟨g, h, hgh, hdef⟩ := htop hlarge
  obtain ⟨c, d, hcd, hk⟩ := unit_kernel (f.kill g h X) (f.kill g h Y)
  have hzero : f.kill g h (fun i => c*X i+d*Y i) = 0 := by
    rw [← hk]
    unfold Data.kill Data.out1 Data.out2
    ring
  have h₁ := other f r g h hf hlarge hgh hdef _ hzero
  have h₂ := hrow (fun i => -d*X i+c*Y i)
  rw [hpair c d, hcd, mul_one] at h₁
  rw [hpair (-d) c, neg_sq, add_comm (d^2), hcd, mul_one] at h₂
  rw [← qual_rotate f X Y c d hcd]
  exact (add_le_add h₁ h₂).trans_eq (sub_add_cancel _ _)

end ATG.Shared

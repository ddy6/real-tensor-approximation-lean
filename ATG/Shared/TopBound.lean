import ATG.Shared.PlaneSpec

/-! Attainment of the largest block quotient and the associated output direction. -/
namespace ATG.Shared

private theorem block_max (f : Data) :
    ∃ r x i j d : ℝ, f.Upper r ∧ x^2+i^2+j^2+d^2 = 1 ∧ f.block f.a x i j d = r := by
  let Q := fun v : EuclideanSpace ℝ (Fin 4) => f.block f.a (v 0) (v 1) (v 2) (v 3)
  have hc : Continuous Q := by
    unfold Q Data.block Data.out1 Data.out2
    fun_prop
  have hn (v : EuclideanSpace ℝ (Fin 4)) : ‖v‖^2 = (v 0)^2+(v 1)^2+(v 2)^2+(v 3)^2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Real.norm_eq_abs, sq_abs]
  obtain ⟨p,hp,hmax⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 4)) 1).exists_isMaxOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) hc.continuousOn
  refine ⟨Q p,p 0,p 1,p 2,p 3,?_,?_,rfl⟩
  · have h (v : EuclideanSpace ℝ (Fin 4)) : Q v ≤ Q p * ‖v‖^2 := by
      by_cases hv : v = 0
      · simp [hv,Q,Data.block,Data.out1,Data.out2]
      have hpos := norm_pos_iff.mpr hv
      have hmem : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
          inv_mul_cancel₀ hpos.ne']
      have hscale (t : ℝ) : Q (t • v) = t^2 * Q v := by
        simp only [Q, Data.block, Data.out1, Data.out2, PiLp.smul_apply, smul_eq_mul]
        ring
      have hm : Q (‖v‖⁻¹ • v) ≤ Q p := hmax hmem
      rw [hscale, inv_pow, inv_mul_le_iff₀ (by positivity), mul_comm] at hm
      exact hm
    intro x i j d
    have hx := h !₂[x,i,j,d]
    rw [hn] at hx
    exact hx
  · rw [← hn, mem_sphere_zero_iff_norm.mp hp, one_pow]

/-- A unit direction carrying the whole squared output, including at zero. -/
private theorem align_output (x y : ℝ) :
    ∃ g h : ℝ, g^2+h^2 = 1 ∧ (g*x+h*y)^2 = x^2+y^2 := by
  by_cases hz : x^2+y^2 = 0
  · refine ⟨1,0,by norm_num,?_⟩
    simp only [one_mul, zero_mul, add_zero]
    linarith only [hz, sq_nonneg x, sq_nonneg y]
  let t := Real.sqrt (x^2+y^2)
  have ht : t^2 = x^2+y^2 := Real.sq_sqrt (by positivity)
  refine ⟨x/t,y/t,?_,?_⟩
  · rw [div_pow, div_pow, ← add_div, ht, div_self hz]
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, ← sq, ← sq, div_pow, ht]
    rw [sq, mul_div_cancel_right₀ _ hz]

private theorem rotate_sq {g h : ℝ} (hu : g^2+h^2 = 1) (x y : ℝ) :
    (g*x+h*y)^2+(-h*x+g*y)^2 = x^2+y^2 := by
  linear_combination (x^2+y^2) * hu

private theorem rotate_dot {g h : ℝ} (hu : g^2+h^2 = 1) (A B i j : ℝ) :
    (g*A+h*B)*(g*i+h*j)+(-h*A+g*B)*(-h*i+g*j) = A*i+B*j := by
  linear_combination (A*i+B*j) * hu

/-- Rotate both the input pair and the coefficients into an output-aligned frame. -/
private theorem defect_at_max (defect : DefectBound) (f : Data) (hf : f.Good)
    {r x i j d : ℝ} (hr : 0 < r) (hu : x^2+i^2+j^2+d^2 = 1)
    (he : f.block f.a x i j d = r) :
    ∃ g h : ℝ, g^2+h^2 = 1 ∧ f.Defect r g h := by
  obtain ⟨g,h,hgh,ho⟩ := align_output (f.out1 f.a x i d) (f.out2 f.a x j d)
  refine ⟨g,h,hgh,?_⟩
  let X := g*f.v+h*f.u
  let Y := f.a*(g*f.m+h*f.n)
  let A := g*f.A+h*f.B
  let B := -h*f.A+g*f.B
  let I := g*i+h*j
  let J := -h*i+g*j
  have hcoef : f.H^2+A^2+B^2 = 1 := by
    rw [add_assoc, show A^2+B^2 = f.A^2+f.B^2 from rotate_sq hgh _ _, ← add_assoc]
    exact hf.2.2.2
  have hnorm : x^2+I^2+J^2 = x^2+i^2+j^2 := by
    rw [add_assoc, show I^2+J^2 = i^2+j^2 from rotate_sq hgh _ _, ← add_assoc]
  have hform : f.H*x+A*I+B*J = f.H*x+f.A*i+f.B*j := by
    rw [add_assoc, show A*I+B*J = f.A*i+f.B*j from rotate_dot hgh _ _ _ _, ← add_assoc]
  have hout : (X*x+I+Y*d)^2 = (f.out1 f.a x i d)^2+(f.out2 f.a x j d)^2 := by
    rw [← ho]
    congr 1
    unfold X Y I Data.out1 Data.out2
    ring
  have hd := defect r X Y f.H A B x I J d hr hcoef
    (by rw [hnorm,hu]; exact zero_lt_one) (by
      rw [hnorm,hu,mul_one,hform,hout]
      unfold Data.block at he
      linarith only [he,hnorm])
  have hX : X^2+(-h*f.v+g*f.u)^2 = f.V := rotate_sq hgh _ _
  have hY : Y^2+(f.a*(-h*f.m+g*f.n))^2 = f.a^2*f.M := by
    unfold Y Data.M
    rw [mul_pow,mul_pow,← mul_add,rotate_sq hgh]
  change (-h*f.v+g*f.u)^2+(f.a*(-h*f.m+g*f.n))^2+
    ((f.H-X*A)^2+(1+X^2)*B^2)/(r+1) ≤ 1+f.V+f.a^2*f.M-r
  linarith only [hd,hX,hY]

theorem top_bound (defect : DefectBound) : TopBound := by
  intro f hf
  obtain ⟨r,x,i,j,d,hub,hu,he⟩ := block_max f
  refine ⟨r,?_,hub,?_⟩
  · have ht := hub 0 0 0 1
    simp only [Data.block, Data.out1, Data.out2, mul_zero, zero_add, add_zero, mul_one,
      zero_pow (by decide : (2 : ℕ) ≠ 0), one_pow, sub_zero] at ht
    exact le_trans (by positivity) ht
  · intro hc
    have hp : 0 < f.C := by unfold Data.C Data.V Data.M; positivity
    exact defect_at_max defect f hf (by linarith only [hp,hc]) hu he

end ATG.Shared

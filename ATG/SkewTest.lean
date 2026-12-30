import ATG.SkewKernel
import ATG.WeightedSkew
import ATG.Consequences

/-! The two real inequalities detected by the missed skew direction. -/
namespace ATG.Frame
open Matrix Finset
noncomputable section

variable {ι : Type*} [Fintype ι]

private def q (x : ι → ℝ) := x ⬝ᵥ x

private theorem qsum (x : ι → ℝ) : q x = ∑ i, x i ^ 2 := by
  simp only [q, dotProduct, sq]

private theorem qp (x : ι → ℝ) : 0 ≤ q x := by
  rw [qsum]
  exact sum_nonneg fun _ _ => sq_nonneg _

private theorem cauchy (x y : ι → ℝ) :
    x ⬝ᵥ y ≤ Real.sqrt (q x) * Real.sqrt (q y) := by
  rw [← Real.sqrt_mul (qp x), qsum, qsum]
  exact Real.le_sqrt_of_sq_le (sum_mul_sq_le_sq_mul_sq univ x y)

private theorem triangle (x y : ι → ℝ) :
    Real.sqrt (q y) ≤ Real.sqrt (q x) + Real.sqrt (q (x-y)) := by
  have he : q y = q x + q (x-y) - 2 * (x ⬝ᵥ (x-y)) := by
    unfold q
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm y x]
    ring
  have hc := cauchy x (-(x-y))
  have hn : q (-(x-y)) = q (x-y) := neg_dotProduct_neg _ _
  rw [dotProduct_neg, hn] at hc
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  linarith only [he, hc, Real.sq_sqrt (qp x), Real.sq_sqrt (qp (x-y))]

private theorem adj (A : Matrix ι ι ℝ) (x y : ι → ℝ) :
    x ⬝ᵥ (A *ᵥ y) = (Aᵀ *ᵥ x) ⬝ᵥ y := by
  rw [dotProduct_mulVec, mulVec_transpose]

variable [DecidableEq ι]

private theorem norm_E (f : Frame ι) (z : ι → ℝ) (hz : q z = 1) :
    q (f.E *ᵥ z) = 1 + q (f.Y *ᵥ z) := by
  unfold q at *
  rw [adj f.E, f.Et, mulVec_mulVec, f.EE, add_mulVec, one_mulVec, add_dotProduct, hz,
    ← mulVec_mulVec, adj f.Y, f.Yt]

private theorem norm_V (f : Frame ι) (z : ι → ℝ) (hz : q z = 1) :
    q (f.Vᵀ *ᵥ z) = 1 := by
  unfold q
  rw [adj f.Vᵀ, transpose_transpose, mulVec_mulVec, f.tv, one_mulVec]
  exact hz

private theorem test_inner (f : Frame ι) (z : ι → ℝ) (hz : q z = 1) :
    (f.E *ᵥ z) ⬝ᵥ (f.J *ᵥ ((1+f.Y*f.Vᵀ) *ᵥ z)) =
      1 + (f.Y *ᵥ z) ⬝ᵥ (f.Vᵀ *ᵥ z) := by
  unfold q at hz
  rw [adj f.J, f.Jt, mulVec_mulVec, Matrix.mul_eq_one_comm.mp f.EJ, one_mulVec,
      add_mulVec, one_mulVec, dotProduct_add, hz, ← mulVec_mulVec, adj f.Y, f.Yt]


/-- A unit vector missed by P detects two constraints. Its pairing with the
weighted image controls the first, and the transposed square error controls
the second. This lemma does not require a skew matrix or a product space. -/
theorem missed_direction (f : Frame ι) (z : ι → ℝ) (δ : ℝ)
    (hz : ∑ i, (z i)^2 = 1) (hp : f.P *ᵥ z = 0)
    (hm : ∑ i, ((f.J *ᵥ ((1+f.Y*f.Vᵀ) *ᵥ z)) i)^2 ≤ δ) :
    7-δ-energy f.Δ ≤ 642519225/100000000 := by
  let x := f.J *ᵥ ((1+f.Y*f.Vᵀ) *ᵥ z)
  let y := f.E *ᵥ z
  let b := Real.sqrt (q (f.Y *ᵥ z))
  have hqz : q z = 1 := (qsum z).trans hz
  have hqx : q x ≤ δ := (qsum x).trans_le hm
  have hqy : q y = 1+b^2 := by
    rw [show q y = _ from norm_E f z hqz, show b^2 = _ from Real.sq_sqrt (qp (f.Y *ᵥ z))]
  have hδ : 0 ≤ δ := (qp x).trans hqx
  have hxy : f.Δᵀ *ᵥ z = x-y := by
    rw [f.delta_transpose, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, Q,
      sub_mulVec, one_mulVec, hp, sub_zero]
  have hl := energy_mulVec f.Δᵀ z
  rw [energy_transpose, hz, mul_one, hxy, ← qsum] at hl
  refine small_score (b := b) (δ := δ) (L := energy f.Δ) le_rfl hδ
    (energy_nonneg _) ?_ ?_
  · rw [← hqy]
    have hw := cauchy (f.Y *ᵥ z) (-(f.Vᵀ *ᵥ z))
    rw [dotProduct_neg, show q (-(f.Vᵀ *ᵥ z)) = q (f.Vᵀ *ᵥ z) from neg_dotProduct_neg _ _,
        norm_V f z hqz, Real.sqrt_one, mul_one] at hw
    have hi : y ⬝ᵥ x = 1 + (f.Y *ᵥ z) ⬝ᵥ (f.Vᵀ *ᵥ z) := test_inner f z hqz
    calc
      1-b ≤ y ⬝ᵥ x := by unfold b; linarith only [hw, hi]
      _ ≤ _ := (cauchy y x).trans (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt hqx) (Real.sqrt_nonneg _))
  · rw [← hqy]
    exact (triangle x y).trans (add_le_add (Real.sqrt_le_sqrt hqx) (Real.sqrt_le_sqrt hl))

private theorem qJ_flat (f : Frame (ι × ι)) (c e : ι → ℝ)
    (ht : ∀ a, f.t a = c a.1 * e a.2) (D : Matrix ι ι ℝ) :
    (∑ a, ((f.J *ᵥ (fun b => D b.1 b.2)) a)^2) =
      ∑ i, ∑ j, (D i j)^2 / (1+(c i*e j)^2) := by
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [J, mulVec_diagonal, mul_pow, Frame.j, div_pow, f.esq, ht, one_pow, one_div,
    inv_mul_eq_div]

/-- Upper bound under the selected orientation of the two singular frames.
The singular factors enter through the mismatch estimate. -/
theorem skew_score (f : Frame (Fin 3 × Fin 3)) (c e : Fin 3 → ℝ)
    (U W : Matrix (Fin 3) (Fin 3) ℝ)
    (ht : ∀ a, f.t a = c a.1 * e a.2) (hv : f.V = cross W U)
    (hU : Uᵀ * U = 1) (hc : ∀ i, 0 < c i) (htr : f.P.trace = 2)
    (hmismatch : (∑ i, ∑ j, ((Uᵀ - diagonal c * W * diagonal e) i j)^2 /
      (1+(c i*e j)^2)) ≤ 3-2*f.N.trace) :
    7-(3-2*f.N.trace)-energy f.Δ ≤ 642519225/100000000 := by
  obtain ⟨H,hs,hn,hp⟩ := skew_kernel c U f.P hc hU f.pp htr
  have hh : energy (diagonal c * H) = 1 := by
    rw [energy_right (U := Uᵀ) (by rw [transpose_transpose, hU])] at hn
    exact hn
  refine f.missed_direction (fun a => (diagonal c * H * Uᵀ) a.1 a.2)
    (3-2*f.N.trace) ?_ hp ?_
  · rw [Fintype.sum_prod_type]
    rwa [energy_entries] at hn
  · rw [f.crossed_left c e U W ht hv, skew_cross_action c e U W H hU hs,
        qJ_flat f c e ht]
    exact (weighted_skew c e H _ hs hh).trans hmismatch

end
end ATG.Frame

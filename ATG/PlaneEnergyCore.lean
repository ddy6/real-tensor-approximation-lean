import ATG.SkewBasis
import ATG.SkewKernel
import ATG.WeightedSkew
import ATG.PlaneTestDefs
import ATG.AngleScalar

/-! The variational estimate for a missed vector and its two test components. -/

namespace ATG.PTest.Energy
open Matrix Finset
noncomputable section

abbrev Grid := Fin 3 × Fin 3
abbrev Pair := Grid → ℝ

def outer (x y : Vec) : Pair := fun a => x a.1 * y a.2
def pad (c x : Vec) := diagonal c *ᵥ x
def twice (c x : Vec) := pad c (pad c x)
def flat (H : Mat) : Pair := fun a => H a.1 a.2
def probe (c : Vec) (U : Mat) (x y : Vec) : Pair := outer (pad c y) (U *ᵥ x)
def mixed (b a d : ℝ) (u v : Pair) := b • (a • u - d • v)
def dual (z w : Pair) := 2 * (z ⬝ᵥ w) - w ⬝ᵥ w

theorem dot_nonneg {ι : Type*} [Fintype ι] (x : ι → ℝ) : 0 ≤ x ⬝ᵥ x :=
  sum_nonneg fun _ _ => mul_self_nonneg _

theorem dot_adj {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (x y : ι → ℝ) :
    x ⬝ᵥ (A *ᵥ y) = (Aᵀ *ᵥ x) ⬝ᵥ y := by
  rw [dotProduct_mulVec, mulVec_transpose]

theorem outer_dot (x y u v : Vec) :
    outer x y ⬝ᵥ outer u v = (x ⬝ᵥ u) * (y ⬝ᵥ v) := by
  simp only [outer, dotProduct, Fintype.sum_prod_type]
  rw [sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  ring

theorem flat_energy (A : Mat) : flat A ⬝ᵥ flat A = energy A := by
  simp only [dotProduct, flat, Fintype.sum_prod_type, energy_entries, sq]

theorem flat_decomp (c x y : Vec) (A H : Mat) (b : ℝ)
    (hh : H = b • (vecMulVec y x - vecMulVec x y)) :
    flat (diagonal c * H * A) = b • (probe c Aᵀ x y - probe c Aᵀ y x) := by
  rw [hh, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
      mul_vecMulVec, mul_vecMulVec, vecMulVec_mul, vecMulVec_mul]
  funext a
  simp only [flat, smul_apply, sub_apply, vecMulVec_apply, probe, outer, pad,
    mulVec_transpose, Pi.smul_apply, Pi.sub_apply]

theorem frame_D_outer (f : Frame Grid) (c e x y : Vec)
    (ht : ∀ a, f.t a = c a.1 * e a.2) :
    f.Y *ᵥ outer x y = outer (pad c x) (pad e y) := by
  funext a
  simp only [Frame.Y, outer, pad, mulVec_diagonal, ht]
  ring

theorem mixed_Y (f : Frame Grid) (b a d : ℝ) (u v : Pair) :
    f.Y *ᵥ mixed b a d u v = mixed b a d (f.Y *ᵥ u) (f.Y *ᵥ v) := by
  simp only [mixed,mulVec_smul,mulVec_sub]

theorem dual_terms (b a d : ℝ) (u v : Pair) :
    dual (b • (u-v)) (mixed b a d u v) =
      b^2 * (Angle.b a * (u ⬝ᵥ u) + Angle.b d * (v ⬝ᵥ v) -
        2*(a+d-a*d)*(u ⬝ᵥ v)) := by
  simp only [dual, mixed, Angle.b, smul_dotProduct, dotProduct_smul, sub_dotProduct,
    dotProduct_sub, smul_eq_mul, dotProduct_comm v u]
  ring

theorem E_dot (f : Frame Grid) (z w : Pair) :
    (f.E *ᵥ z) ⬝ᵥ (f.E *ᵥ w) = z ⬝ᵥ w + (f.Y *ᵥ z) ⬝ᵥ (f.Y *ᵥ w) := by
  rw [dot_adj f.E, f.Et, mulVec_mulVec, f.EE, add_mulVec, one_mulVec, add_dotProduct,
      ← mulVec_mulVec, dot_adj f.Y, f.Yt]

/-- Test the transposed square error against the negative of E w. -/
theorem dual_loss (f : Frame Grid) (z w u : Pair) (hz : z ⬝ᵥ z = 1)
    (he : f.Δᵀ *ᵥ z = f.J *ᵥ u - f.E *ᵥ z) :
    dual z w + dual (f.Y *ᵥ z) (f.Y *ᵥ w) - 2 * (u ⬝ᵥ w) ≤ energy f.Δ := by
  have h := energy_mulVec f.Δᵀ z
  have hd (x : Pair) : (∑ i, x i ^ 2) = x ⬝ᵥ x := by simp only [dotProduct, sq]
  rw [hd, hd, hz, energy_transpose, mul_one] at h
  have hn := dot_nonneg (f.Δᵀ *ᵥ z + f.E *ᵥ w)
  rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm (f.E *ᵥ w) (f.Δᵀ *ᵥ z)] at hn
  have hm : (f.Δᵀ *ᵥ z) ⬝ᵥ (f.E *ᵥ w) =
      u ⬝ᵥ w - (z ⬝ᵥ w + (f.Y *ᵥ z) ⬝ᵥ (f.Y *ᵥ w)) := by
    rw [he, sub_dotProduct, E_dot, dot_adj f.E, f.Et, mulVec_mulVec, f.EJ, one_mulVec]
  rw [hm, E_dot] at hn
  unfold dual
  linarith only [h,hn]

end
end ATG.PTest.Energy

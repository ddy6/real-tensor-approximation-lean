import ATG.Energy
import Mathlib.LinearAlgebra.Matrix.Spectrum
import Mathlib.Tactic.FinCases

/-! The supporting plane of a real skew matrix of size three.
A nonzero eigenvector of the weighted Gram matrix and its skew image
give both orthogonality relations without a coordinate choice for the plane. -/
namespace ATG
open Matrix Finset
noncomputable section

private abbrev ThreeVec := Fin 3 → ℝ
private abbrev ThreeMat := Matrix (Fin 3) (Fin 3) ℝ

set_option maxHeartbeats 1200000 in
/-- In dimension three, a skew matrix is determined by a unit vector
in its range and the image of that vector. -/
private theorem support_identity (H : ThreeMat) (hs : Hᵀ = -H)
    (x : ThreeVec) (hx : x ⬝ᵥ x = 1) (hr : ∃ z, H *ᵥ z = x) :
    H = vecMulVec (H *ᵥ x) x - vecMulVec x (H *ᵥ x) := by
  have hrev (i j : Fin 3) : H j i = -H i j :=
    congrArg (fun A : ThreeMat => A i j) hs
  have hd (i : Fin 3) : H i i = 0 := by linarith only [hrev i i]
  suffices (x ⬝ᵥ x) • H = vecMulVec (H *ᵥ x) x - vecMulVec x (H *ᵥ x) by
    simpa only [hx, one_smul] using this
  obtain ⟨z,rfl⟩ := hr
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mulVec, dotProduct, vecMulVec, Fin.sum_univ_succ, hd, hrev 0 1, hrev 0 2, hrev 1 2] <;>
    ring

private theorem unit_scale (z : ThreeVec) (hz : z ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ (r⁻¹ • z) ⬝ᵥ (r⁻¹ • z) = 1 := by
  have hpos : 0 < z ⬝ᵥ z := lt_of_le_of_ne
    (sum_nonneg fun _ _ => mul_self_nonneg _) (Ne.symm (mt dotProduct_self_eq_zero.mp hz))
  have hr := Real.sqrt_pos.mpr hpos
  refine ⟨_,hr,?_⟩
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq,
      inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']

private theorem vm_action (x y z : ThreeVec) :
    vecMulVec x y *ᵥ z = (y ⬝ᵥ z) • x := by
  ext i
  simp only [mulVec, vecMulVec, of_apply, dotProduct, Pi.smul_apply, smul_eq_mul, sum_mul]
  apply sum_congr rfl
  intro j _
  ring

private theorem gram_unit_eigen (A : ThreeMat) (hn : energy A = 1) :
    ∃ (x : ThreeVec) (t : ℝ), t ≠ 0 ∧ x ⬝ᵥ x = 1 ∧ (Aᵀ*A) *ᵥ x = t • x := by
  have hA : (Aᵀ*A).IsHermitian := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using isHermitian_transpose_mul_self A
  have hne : Aᵀ*A ≠ 0 := by
    intro h
    rw [energy,h,trace_zero] at hn
    exact zero_ne_one hn
  obtain ⟨v,t,ht,hv,hev⟩ := hA.exists_eigenvector_of_ne_zero hne
  obtain ⟨r,_,hx⟩ := unit_scale v hv
  refine ⟨_,t,ht,hx,?_⟩
  rw [mulVec_smul,hev,smul_comm]

private theorem unit_eigen_support (c : ThreeVec) (H : ThreeMat) (hs : Hᵀ = -H)
    (hn : energy (diagonal c * H) = 1) :
    ∃ (x y : ThreeVec) (b : ℝ), x ⬝ᵥ x = 1 ∧ y ⬝ᵥ y = 1 ∧ x ⬝ᵥ y = 0 ∧
      (diagonal c *ᵥ x) ⬝ᵥ (diagonal c *ᵥ y) = 0 ∧
      H = b • (vecMulVec y x - vecMulVec x y) := by
  let C := diagonal c
  let A := C * H
  obtain ⟨x,t,ht,hx,hev⟩ := gram_unit_eigen A hn
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, zero_dotProduct] at hx
    exact zero_ne_one hx
  have htx : H *ᵥ (C *ᵥ (A *ᵥ x)) = (-t) • x := by
    have hp : Aᵀ = -(H * C) := by
      unfold A C
      rw [transpose_mul, hs, Matrix.neg_mul, diagonal_transpose]
    rw [← mulVec_mulVec, hp, neg_mulVec, ← mulVec_mulVec] at hev
    rw [neg_smul, ← hev, neg_neg]
  have hr : ∃ z, H *ᵥ z = x := by
    refine ⟨(-t)⁻¹ • (C *ᵥ (A *ᵥ x)), ?_⟩
    rw [mulVec_smul, htx, inv_smul_smul₀ (neg_ne_zero.mpr ht)]
  have hrepr := support_identity H hs x hx hr
  let w := H *ᵥ x
  have hw : w ≠ 0 := by
    intro hz
    have h0 : A *ᵥ x = 0 := by unfold A; rw [← mulVec_mulVec, show H *ᵥ x = 0 from hz, mulVec_zero]
    rw [← mulVec_mulVec, h0, mulVec_zero] at hev
    exact (smul_ne_zero ht hx0) hev.symm
  have hxw : x ⬝ᵥ w = 0 := by
    have he : x ⬝ᵥ w = -(x ⬝ᵥ w) := by
      unfold w
      conv_lhs => rw [dotProduct_mulVec, ← mulVec_transpose, hs, neg_mulVec, neg_dotProduct, dotProduct_comm]
    linarith
  have hww : H *ᵥ w = -(w ⬝ᵥ w) • x := by
    change H = vecMulVec w x - vecMulVec x w at hrepr
    rw [hrepr, sub_mulVec, vm_action, vm_action, hxw, zero_smul, zero_sub, neg_smul]
  have hact : A *ᵥ w = -(w ⬝ᵥ w) • (C *ᵥ x) := by
    unfold A
    rw [← mulVec_mulVec, hww, mulVec_smul]
  have hz : (A *ᵥ w) ⬝ᵥ (A *ᵥ x) = 0 := by
    have h : w ⬝ᵥ ((Aᵀ*A) *ᵥ x) = 0 := by
      rw [hev, dotProduct_smul, dotProduct_comm, hxw, smul_zero]
    rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose] at h
    exact h
  have hcw : (C *ᵥ x) ⬝ᵥ (C *ᵥ w) = 0 := by
    have hAx : A *ᵥ x = C *ᵥ w := (mulVec_mulVec x C H).symm
    rw [hact,hAx, smul_dotProduct, smul_eq_mul] at hz
    exact (mul_eq_zero.mp hz).resolve_left
      (neg_ne_zero.mpr (mt dotProduct_self_eq_zero.mp hw))
  obtain ⟨b,hb,hy⟩ := unit_scale w hw
  refine ⟨x,b⁻¹ • w,b,hx,hy,?_,?_,?_⟩
  · rw [dotProduct_smul, hxw, smul_zero]
  · rw [mulVec_smul, dotProduct_smul, show (diagonal c *ᵥ x) ⬝ᵥ (diagonal c *ᵥ w) = 0 from hcw,
      smul_zero]
  · rw [smul_vecMulVec, vecMulVec_smul, ← smul_sub, smul_inv_smul₀ hb.ne']
    exact hrepr

/-- The supporting plane admits a real orthonormal pair whose images
under the left diagonal factor are orthogonal and ordered by squared
length. The scalar b carries the sign of the orientation.
Strict positivity of c is not needed for the decomposition. -/
theorem skew_basis (c : Fin 3 → ℝ) (H : Matrix (Fin 3) (Fin 3) ℝ)
    (hs : Hᵀ = -H) (hn : energy (diagonal c * H) = 1) :
    ∃ (x y : Fin 3 → ℝ) (b : ℝ), x ⬝ᵥ x = 1 ∧ y ⬝ᵥ y = 1 ∧ x ⬝ᵥ y = 0 ∧
      (diagonal c *ᵥ x) ⬝ᵥ (diagonal c *ᵥ y) = 0 ∧
      (diagonal c *ᵥ x) ⬝ᵥ (diagonal c *ᵥ x) ≤ (diagonal c *ᵥ y) ⬝ᵥ (diagonal c *ᵥ y) ∧
      H = b • (vecMulVec y x - vecMulVec x y) := by
  obtain ⟨x,y,b,hx,hy,hxy,hc,hr⟩ := unit_eigen_support c H hs hn
  rcases le_total ((diagonal c *ᵥ x) ⬝ᵥ (diagonal c *ᵥ x))
      ((diagonal c *ᵥ y) ⬝ᵥ (diagonal c *ᵥ y)) with h|h
  · exact ⟨x,y,b,hx,hy,hxy,hc,h,hr⟩
  · refine ⟨y,x,-b,hy,hx,?_,?_,h,?_⟩
    · rwa [dotProduct_comm]
    · rwa [dotProduct_comm]
    · rw [neg_smul, ← smul_neg, neg_sub]
      exact hr

end
end ATG

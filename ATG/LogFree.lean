import ATG.Geometry
import ATG.Energy
import ATG.Coordinates
import ATG.SVD

/-! A proof of the explicit log-free estimate for real finite matrices.
The two singular frames, their overlap weights and both projection traces
are derived from the input factors and the ordinary rank constraint. -/

namespace ATG
open Matrix Finset
open scoped InnerProductSpace Kronecker
noncomputable section

namespace LogFree
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def column (A : Matrix ι ι ℝ) (i : ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (A.col i)

omit [DecidableEq ι] in
theorem column_inner (A B : Matrix ι ι ℝ) (i j : ι) :
    ⟪column A i,column B j⟫_ℝ = (Aᵀ * B) i j := by
  rw [column, column, EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]
  rfl

theorem column_unit {A : Matrix ι ι ℝ} (hA : Aᵀ * A = 1) (i : ι) :
    ‖column A i‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← real_inner_self_eq_norm_sq, column_inner, hA, one_apply_eq, one_pow]

omit [DecidableEq ι] in
theorem column_energy (A : Matrix ι ι ℝ) : ∑ i, ‖column A i‖^2 = energy A := by
  simp_rw [← real_inner_self_eq_norm_sq, column_inner]
  rfl

theorem column_map (A B : Matrix ι ι ℝ) (i : ι) :
    A.toEuclideanLin (column B i) = column (A * B) i := rfl

theorem orth_map {Q : Matrix ι ι ℝ} (hT : Qᵀ = Q) (hQ : Q*Q = Q)
    (y z : EuclideanSpace ℝ ι) :
    ⟪Q.toEuclideanLin y,Q.toEuclideanLin z⟫_ℝ = ⟪Q.toEuclideanLin y,z⟫_ℝ := by
  have hadj : Q.toEuclideanLin.adjoint = Q.toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial, hT]
  have hid : Q.toEuclideanLin (Q.toEuclideanLin y) = Q.toEuclideanLin y := by
    simp only [Matrix.toEuclideanLin_apply, WithLp.ofLp_toLp, Matrix.mulVec_mulVec, hQ]
  rw [← LinearMap.adjoint_inner_left, hadj, hid]

theorem contract_map {Q : Matrix ι ι ℝ} (hT : Qᵀ = Q) (hQ : Q*Q = Q)
    (y : EuclideanSpace ℝ ι) : ‖Q.toEuclideanLin y‖ ≤ ‖y‖ := by
  have h := real_inner_le_norm (Q.toEuclideanLin y) y
  rw [← orth_map hT hQ, real_inner_self_eq_norm_sq] at h
  nlinarith only [h, norm_nonneg y]

theorem column_left {P L : Matrix ι ι ℝ} (hPt : Pᵀ = P) (hP : P * P = P)
    (hL : L * Lᵀ = 1) :
    ∑ i, ‖(1-P).toEuclideanLin (column L i) - column L i‖^2 = trace P := by
  have hh (i) : (1-P).toEuclideanLin (column L i) - column L i = column (-(P*L)) i := by
    rw [column_map, Matrix.sub_mul, Matrix.one_mul]
    ext k
    change (L - P * L) k i - L k i = (-(P*L)) k i
    rw [sub_apply, neg_apply]
    ring
  simp_rw [hh]
  rw [column_energy, energy_neg, energy_right hL, energy, hPt, hP]

theorem column_right {P R : Matrix ι ι ℝ} (hPt : Pᵀ = P) (hP : P * P = P)
    (hR : R * Rᵀ = 1) :
    ∑ i, (1 - ‖(1-P).toEuclideanLin (column R i)‖^2) = trace P := by
  have hs := energy_split hPt hP R
  have hpval : energy P = trace P := by rw [energy, hPt, hP]
  rw [energy_right hR, energy_right hR, hpval] at hs
  have hval : energy R = Fintype.card ι := by
    rw [← energy_transpose, energy, transpose_transpose, hR, trace_one]
  simp_rw [column_map]
  rw [sum_sub_distrib, column_energy, energy_right hR, sum_const, card_univ, nsmul_eq_mul, mul_one]
  linarith only [hs,hval]

theorem column_score (M Y L R : Matrix ι ι ℝ) (t : ι → ℝ)
    (hY : Y * R = L * diagonal t) (hR : R * Rᵀ = 1) :
    ∑ i, (1 - ‖column R i - (column (M*R) i + t i • column L i)‖^2) =
      2*trace (M+Y) - energy (M+Y) := by
  have hh (i) : column R i - (column (M*R) i + t i • column L i) =
      column ((1-(M+Y))*R) i := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.add_mul, hY]
    ext j
    change R j i - ((M*R) j i + t i * L j i) =
      (R - (M*R + L*diagonal t)) j i
    rw [sub_apply, add_apply, Matrix.mul_diagonal, mul_comm (t i)]
  simp_rw [hh]
  rw [sum_sub_distrib, column_energy, energy_right hR, sum_const, card_univ, nsmul_eq_mul,
    mul_one, energy_shift]

theorem row_sq {A : Matrix ι ι ℝ} (h : A * Aᵀ = 1) (i : ι) :
    ∑ j, (A i j)^2 = 1 := by
  have hh := congrArg (fun B : Matrix ι ι ℝ => B i i) h
  simpa only [Matrix.mul_apply, transpose_apply, one_apply_eq, sq] using hh

theorem col_sq {A : Matrix ι ι ℝ} (h : Aᵀ * A = 1) (i : ι) :
    ∑ j, (A j i)^2 = 1 := by
  have hh := congrArg (fun B : Matrix ι ι ℝ => B i i) h
  simpa only [Matrix.mul_apply, transpose_apply, one_apply_eq, sq] using hh

/-- The overlap of the two singular bases is controlled in both marginals. -/
theorem crossed_weights {U V Z W : Matrix ι ι ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hZ : Zᵀ * Z = 1) (hW : Wᵀ * W = 1) :
    Weights (fun a => |⟪column (U ⊗ₖ Z) a, column (cross W V) a⟫_ℝ|) := by
  let A := Uᵀ * W
  let B := Zᵀ * V
  have hA : Aᵀ * A = 1 := by
    unfold A
    rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc U,
      Matrix.mul_eq_one_comm.mp hU, Matrix.one_mul, hW]
  have hB : Bᵀ * B = 1 := by
    unfold B
    rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc Z,
      Matrix.mul_eq_one_comm.mp hZ, Matrix.one_mul, hV]
  refine weights_of_products (A := fun a => A a.1 a.2) (B := fun a => B a.2 a.1) ?_
    (row_sq (Matrix.mul_eq_one_comm.mp hA)) (col_sq hB)
    (col_sq hA) (row_sq (Matrix.mul_eq_one_comm.mp hB))
  intro a
  rw [column_inner, show (U ⊗ₖ Z)ᵀ = Uᵀ ⊗ₖ Zᵀ by rfl, kronecker_mul_cross]
  rfl

end LogFree

open LogFree in
/-- Explicit log-free approximation bound for one arbitrary crossed term and
an ordinary matrix of rank at most m. No regularity or simultaneous
diagonalization of the crossed factors is assumed. -/
theorem matrix_log_free {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C E : Matrix ι ι ℝ) (M : Matrix (ι × ι) (ι × ι) ℝ)
    (m : ℕ) (hr : M.rank ≤ m) (hm : m ≤ Fintype.card (ι × ι)) (hm0 : 0 < m) :
    2 * trace (M + cross C E) - energy (M + cross C E) ≤
      2*(m:ℝ) + 2*Real.sqrt m + 1 := by
  obtain ⟨U,V,c,hU,_,hV,_,hc,hCV⟩ := exists_real_svd C
  obtain ⟨Z,W,e,hZ,_,hW,_,he,hEW⟩ := exists_real_svd E
  let L := U ⊗ₖ Z
  let R := cross W V
  let t (a : ι × ι) := c a.1 * e a.2
  have hL : Lᵀ * L = 1 := by
    change (Uᵀ ⊗ₖ Zᵀ) * (U ⊗ₖ Z) = 1
    rw [← mul_kronecker_mul, hU, hZ, one_kronecker_one]
  have hR : Rᵀ * R = 1 := by
    unfold R
    rw [cross_transpose, cross_mul_cross, hV, hW, one_kronecker_one]
  have hY : cross C E * R = L * diagonal t := by
    unfold R
    rw [cross_mul_cross, hCV, hEW, mul_kronecker_mul, diagonal_kronecker_diagonal]
  obtain ⟨P,hPt,hPP,hPM,htr⟩ := exists_complement M m hr hm
  have hQt : (1-P)ᵀ = 1-P := by rw [transpose_sub, transpose_one, hPt]
  have hQQ : (1-P)*(1-P) = 1-P := by
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,hPP,sub_self,sub_zero]
  have hx (a) : (1-P).toEuclideanLin (column (M*R) a) = 0 := by
    rw [column_map, ← Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul, hPM, sub_self,
      Matrix.zero_mul]
    exact WithLp.toLp_zero 2
  have hs := singular_bound (m := m) (by exact_mod_cast hm0)
    (1-P).toEuclideanLin (contract_map hQt hQQ) (orth_map hQt hQQ)
    (column L) (column R) (column (M*R)) (column_unit hL) (column_unit hR) hx
    ((column_left hPt hPP (Matrix.mul_eq_one_comm.mp hL)).trans htr)
    ((column_right hPt hPP (Matrix.mul_eq_one_comm.mp hR)).trans htr)
    (crossed_weights hU hV hZ hW) c e hc he
  rw [← column_score M (cross C E) L R t hY (Matrix.mul_eq_one_comm.mp hR)]
  exact hs

end
end ATG

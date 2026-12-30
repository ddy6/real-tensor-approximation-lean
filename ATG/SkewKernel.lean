import ATG.Coordinates
import ATG.Frame
import Mathlib.Tactic.FinCases

/-! A rank-two projection misses a normalized weighted skew direction. -/

namespace ATG
open Matrix Module Finset
noncomputable section

private abbrev I := Fin 3
private abbrev M := Matrix I I ℝ

/-- A linear parametrization of the three-dimensional real skew space. -/
private def skewParam : (I → ℝ) →ₗ[ℝ] M where
  toFun a := !![0, a 0, a 1; -a 0, 0, a 2; -a 1, -a 2, 0]
  map_add' a b := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [add_comm]
  map_smul' r a := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp

private theorem skewParam_skew (a : I → ℝ) : (skewParam a)ᵀ = -skewParam a := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [skewParam]

private theorem skewParam_ne_zero {a : I → ℝ} (ha : a ≠ 0) : skewParam a ≠ 0 := by
  intro h
  apply ha
  funext i
  fin_cases i
  · exact congrArg (fun A : M => A 0 1) h
  · exact congrArg (fun A : M => A 0 2) h
  · exact congrArg (fun A : M => A 1 2) h

private def weightedSkew (c : I → ℝ) (U : M) : (I → ℝ) →ₗ[ℝ] (I × I → ℝ) where
  toFun a ij := (diagonal c * skewParam a * Uᵀ) ij.1 ij.2
  map_add' a b := by
    funext ij
    simp only [map_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, Pi.add_apply]
  map_smul' r a := by
    funext ij
    simp only [map_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply,
      Pi.smul_apply, RingHom.id_apply]

/-- The trace of an idempotent computes the dimension of its image directly. -/
theorem idempotent_range_finrank {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℝ) (hp : P * P = P) :
    (finrank ℝ (LinearMap.range P.toLin') : ℝ) = P.trace := by
  have hproj : LinearMap.IsProj (LinearMap.range P.toLin') P.toLin' := by
    refine ⟨LinearMap.mem_range_self _, ?_⟩
    rintro _ ⟨x, rfl⟩
    rw [← Matrix.toLin'_mul_apply, hp]
  rw [← hproj.trace, Matrix.trace_toLin'_eq]

private theorem missed (P : Matrix (I × I) (I × I) ℝ) (hp : P*P=P) (ht : P.trace=2)
    (f : (I → ℝ) →ₗ[ℝ] (I × I → ℝ)) :
    ∃ a, a ≠ 0 ∧ P *ᵥ f a = 0 := by
  have hr : finrank ℝ (LinearMap.range P.toLin') = 2 := by
    exact_mod_cast ((idempotent_range_finrank P hp).trans ht)
  let T := P.toLin'.rangeRestrict.comp f
  have hfail : ¬ Function.Injective T := by
    intro hinj
    have hh := LinearMap.finrank_le_finrank_of_injective hinj
    rw [hr, Module.finrank_pi, Fintype.card_fin] at hh
    omega
  obtain ⟨a,b,hab,hne⟩ := Function.not_injective_iff.mp hfail
  refine ⟨a-b, sub_ne_zero.mpr hne, ?_⟩
  have h0 : T (a-b) = 0 := by rw [map_sub, hab, sub_self]
  exact congrArg Subtype.val h0

private theorem energy_pos_of_ne_zero {ι : Type*} [Fintype ι] {X : Matrix ι ι ℝ} (h : X ≠ 0) :
    0 < energy X := by
  refine lt_of_le_of_ne (energy_nonneg _) ?_
  intro he
  apply h
  rw [energy_entries] at he
  ext i j
  have hi := (sum_eq_zero_iff_of_nonneg (fun _ _ => sum_nonneg (fun _ _ =>
    sq_nonneg _))).mp he.symm i (mem_univ i)
  exact sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp
    hi j (mem_univ j))

/-- A real idempotent of trace two misses a weighted skew matrix of unit
Frobenius norm. Symmetry of the idempotent is unnecessary for this step. -/
theorem skew_kernel (c : Fin 3 → ℝ) (U : Matrix (Fin 3) (Fin 3) ℝ)
    (P : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ)
    (hc : ∀ i, 0 < c i) (hU : Uᵀ * U = 1) (hp : P * P = P) (ht : P.trace = 2) :
    ∃ H : Matrix (Fin 3) (Fin 3) ℝ, Hᵀ = -H ∧ energy (diagonal c * H * Uᵀ) = 1 ∧
      P *ᵥ (fun a => (diagonal c * H * Uᵀ) a.1 a.2) = 0 := by
  obtain ⟨a,ha,hzero⟩ := missed P hp ht (weightedSkew c U)
  let X := diagonal c * skewParam a * Uᵀ
  have hx : X ≠ 0 := by
    intro he
    apply skewParam_ne_zero ha
    have hxU := congrArg (fun A : M => A * U) he
    dsimp only [X] at hxU
    rw [Matrix.mul_assoc, hU, Matrix.mul_one, Matrix.zero_mul] at hxU
    ext i j
    have hij := congrArg (fun A : M => A i j) hxU
    simp only [diagonal_mul, zero_apply] at hij
    exact (mul_eq_zero.mp hij).resolve_left (hc i).ne'
  have hpos := energy_pos_of_ne_zero hx
  let t := (Real.sqrt (energy X))⁻¹
  refine ⟨t • skewParam a, ?_, ?_, ?_⟩
  · rw [transpose_smul, skewParam_skew, smul_neg]
  · rw [Matrix.mul_smul, Matrix.smul_mul]
    have hscale : energy (t • X) = t^2 * energy X := by
      simp only [energy_entries, smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
    rw [hscale]
    unfold t
    rw [inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  · rw [Matrix.mul_smul, Matrix.smul_mul]
    change P *ᵥ (t • weightedSkew c U a) = 0
    rw [mulVec_smul, hzero, smul_zero]

/-- The matrix of a crossed channel sends the flattened array A to C Aᵀ Eᵀ. -/
theorem cross_mulVec_matrix {ι : Type*} [Fintype ι] (C E A : Matrix ι ι ℝ) :
    cross C E *ᵥ (fun a => A a.1 a.2) = (fun a => (C * Aᵀ * Eᵀ) a.1 a.2) := by
  funext ⟨i,j⟩
  simp only [mulVec, dotProduct, cross, of_apply, Fintype.sum_prod_type,
    Matrix.mul_apply, transpose_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro l _
  ring

/-- The crossed channel plus the identity on the weighted skew direction
factors through the single inverse-error matrix. -/
theorem skew_cross_action {ι : Type*} [Fintype ι] [DecidableEq ι] (c e : ι → ℝ)
    (U W H : Matrix ι ι ℝ) (hU : Uᵀ * U = 1) (hH : Hᵀ = -H) :
    (1 + cross (diagonal c * Uᵀ) (diagonal e * Wᵀ)) *ᵥ
        (fun a => (diagonal c * H * Uᵀ) a.1 a.2) =
      (fun a => (diagonal c * H * (Uᵀ - diagonal c * W * diagonal e)) a.1 a.2) := by
  rw [add_mulVec, one_mulVec, cross_mulVec_matrix]
  have hact : diagonal c * H * Uᵀ +
      diagonal c * Uᵀ * (diagonal c * H * Uᵀ)ᵀ * (diagonal e * Wᵀ)ᵀ =
      diagonal c * H * (Uᵀ - diagonal c * W * diagonal e) := by
    simp only [transpose_mul, transpose_transpose, diagonal_transpose, hH,
      Matrix.mul_add, Matrix.mul_neg, Matrix.neg_mul, sub_eq_add_neg]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U, hU, Matrix.one_mul]
  exact congrArg (fun A : Matrix ι ι ℝ => fun a : ι × ι => A a.1 a.2) hact


namespace Frame
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The left-coordinate representation of the crossed term in a product frame. -/
theorem crossed_left (f : Frame (ι × ι)) (c e : ι → ℝ) (U W : Matrix ι ι ℝ)
    (ht : ∀ a, f.t a = c a.1 * e a.2) (hv : f.V = cross W U) :
    f.Y * f.Vᵀ = cross (diagonal c * Uᵀ) (diagonal e * Wᵀ) := by
  rw [Y, hv, cross_transpose]
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [diagonal_mul, ht, cross, of_apply]
  ring

/-- The transposed square-error operator in left coordinates. -/
theorem delta_transpose (f : Frame ι) :
    f.Δᵀ = f.J * (1 + f.Y * f.Vᵀ) - f.E * f.Q := by
  have hjy : f.J * f.Y = f.T := by
    rw [← f.ET, ← Matrix.mul_assoc, Matrix.mul_eq_one_comm.mp f.EJ, Matrix.one_mul]
  rw [Δ, R, transpose_sub, transpose_add, transpose_mul, transpose_mul, f.Jt, f.Tt,
      f.Et, f.Qt, Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, hjy]

/-- On the missed direction the transposed error is a weighted inverse
mismatch minus the inversely weighted direction itself. -/
theorem skew_delta_action (f : Frame (ι × ι)) (c e : ι → ℝ) (U W H : Matrix ι ι ℝ)
    (ht : ∀ a, f.t a = c a.1 * e a.2) (hv : f.V = cross W U)
    (hU : Uᵀ * U = 1) (hH : Hᵀ = -H)
    (hP : f.P *ᵥ (fun a => (diagonal c * H * Uᵀ) a.1 a.2) = 0) :
    f.Δᵀ *ᵥ (fun a => (diagonal c * H * Uᵀ) a.1 a.2) =
      f.J *ᵥ (fun a => (diagonal c * H * (Uᵀ - diagonal c * W * diagonal e)) a.1 a.2)
      - f.E *ᵥ (fun a => (diagonal c * H * Uᵀ) a.1 a.2) := by
  rw [f.delta_transpose, f.crossed_left c e U W ht hv, sub_mulVec, ← mulVec_mulVec,
      skew_cross_action c e U W H hU hH, ← mulVec_mulVec, Q, sub_mulVec, one_mulVec,
      hP, sub_zero]

end Frame
end
end ATG

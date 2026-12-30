import ATG.StrictGrid

/-! Strict exclusion of all rank-deficient crossed factors in dimension three. -/

namespace ATG
open Matrix Finset SmallCoordinates
open scoped Kronecker
noncomputable section

namespace Strict

private theorem zero_of_rank (C X V : Mat) (c : I → ℝ)
    (hX : Xᵀ*X=1) (hCV : C*V=X*diagonal c) (hr : C.rank < 3) :
    ∃ i, c i = 0 := by
  have hd : diagonal c = Xᵀ * (C*V) := by
    rw [hCV, ← Matrix.mul_assoc, hX, Matrix.one_mul]
  have hlt : (diagonal c).rank < 3 := by
    rw [hd]
    exact lt_of_le_of_lt ((rank_mul_le_right _ _).trans (rank_mul_le_left _ _)) hr
  by_contra! hz
  have hinv : diagonal c * diagonal (fun i => (c i)⁻¹) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun i => mul_inv_cancel₀ (hz i))
  have h := Matrix.rank_mul_le_left (diagonal c) (diagonal fun i => (c i)⁻¹)
  rw [hinv, rank_one, Fintype.card_fin] at h
  exact (not_lt_of_ge h) hlt

private theorem strict_in_basis (C E : Mat) (M : Big) (hr : M.rank ≤ 2)
    (L R : Big) (c e : I → ℝ) (U W : Mat)
    (hL : Lᵀ * L = 1) (hR : Rᵀ * R = 1)
    (hY : Lᵀ * cross C E * R = diagonal (fun a : Grid => c a.1 * e a.2))
    (hV : Lᵀ * R = cross W U)
    (hU : Uᵀ * U = 1) (hW : Wᵀ * W = 1)
    (hc : ∀ i, 0 ≤ c i) (he : ∀ i, 0 ≤ e i)
    (hz : (∃ i, c i = 0) ∨ (∃ j, e j = 0)) :
    2*trace (M+cross C E) - energy (M+cross C E) < 6 := by
  let X := Lᵀ * M * R
  have hX : X.rank ≤ 2 :=
    (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans hr)
  obtain ⟨P,hPt,hPP,hPX,htr⟩ := exists_complement X 2 hX (by decide)
  have hVt : (Lᵀ*R)ᵀ * (Lᵀ*R) = 1 := by
    rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc L,
        Matrix.mul_eq_one_comm.mp hL, Matrix.one_mul, hR]
  let f : Frame Grid := ⟨Lᵀ * R, P, fun a => c a.1 * e a.2, hVt,
    Matrix.mul_eq_one_comm.mp hVt, hPt, hPP, fun a => mul_nonneg (hc _) (he _)⟩
  have hf : f.P.trace = 2 := by simpa using htr
  have heq : f.V - (X+f.Y) = Lᵀ * (1-(M+cross C E)) * R := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_add, Matrix.sub_mul,
      Matrix.add_mul, hY]
    rfl
  have hp := f.projected X hPX
  rw [heq, energy_right (Matrix.mul_eq_one_comm.mp hR),
    energy_left (by rw [transpose_transpose, Matrix.mul_eq_one_comm.mp hL]),
    energy_shift] at hp
  exact hp.trans_lt (strict_frame f c e U W (fun _ => rfl) hV hU hW hf hz)

end Strict

/-- No finite representation with a singular crossed factor reaches the
limiting lower score of six. This statement is for arbitrary real factors. -/
theorem singular_strict (C E : Matrix (Fin 3) (Fin 3) ℝ)
    (M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ)
    (hr : M.rank ≤ 2) (hs : C.rank < 3 ∨ E.rank < 3) :
    2*trace (M+cross C E) - energy (M+cross C E) < 6 := by
  obtain ⟨X,V,c,hX,hX',hV,_,hc,hCV⟩ := exists_real_svd C
  obtain ⟨Z,Y,e,hZ,hZ',hY,_,he,hEY⟩ := exists_real_svd E
  have hz : (∃ i, c i = 0) ∨ (∃ j, e j = 0) :=
    hs.imp (Strict.zero_of_rank C X V c hX hCV) (Strict.zero_of_rank E Z Y e hZ hEY)
  let U := Zᵀ * V
  let W := Xᵀ * Y
  have hu : Uᵀ * U = 1 := by
    unfold U
    rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc Z,
      hZ', Matrix.one_mul, hV]
  have hw : Wᵀ * W = 1 := by
    unfold W
    rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc X,
      hX', Matrix.one_mul, hY]
  let L := X ⊗ₖ Z
  let R := cross Y V
  have hLt : Lᵀ = Xᵀ ⊗ₖ Zᵀ := rfl
  have hL : Lᵀ * L = 1 := by
    rw [hLt]
    unfold L
    rw [← mul_kronecker_mul, hX, hZ, one_kronecker_one]
  have hR : Rᵀ * R = 1 := by
    unfold R
    rw [cross_transpose, cross_mul_cross, hV, hY, one_kronecker_one]
  have hd : Lᵀ * cross C E * R = diagonal (fun a : Grid => c a.1 * e a.2) := by
    rw [Matrix.mul_assoc]
    unfold R
    rw [cross_mul_cross, hCV, hEY, mul_kronecker_mul, diagonal_kronecker_diagonal,
      ← Matrix.mul_assoc, hL, Matrix.one_mul]
  have hv : Lᵀ * R = cross W U := by
    rw [hLt]
    exact kronecker_mul_cross Xᵀ Zᵀ Y V
  exact Strict.strict_in_basis C E M hr L R c e U W hL hR hd hv hu hw hc he hz

/-- Rescaling preserves both rank restrictions, so the trace ratio of a
finite tensor with a singular crossed factor is also strictly below six. -/
theorem singular_ratio_strict (C E : Matrix (Fin 3) (Fin 3) ℝ)
    (M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ)
    (hr : M.rank ≤ 2) (hs : C.rank < 3 ∨ E.rank < 3) (hx : 0 < energy (M+cross C E)) :
    (trace (M+cross C E))^2 / energy (M+cross C E) < 6 := by
  let X := M+cross C E
  let a := trace X / energy X
  have hscale {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
      (a • A).rank ≤ A.rank := by
    rw [show a • A = (a • (1 : Matrix ι ι ℝ))*A by rw [Matrix.smul_mul, Matrix.one_mul]]
    exact rank_mul_le_right _ _
  have h := singular_strict (a • C) E (a • M) ((hscale M).trans hr)
    (hs.imp_left (fun hh => lt_of_le_of_lt (hscale C) hh))
  have hcross : cross (a • C) E = a • cross C E := by
    ext i j
    simp [cross, mul_assoc]
  rw [hcross, ← smul_add, trace_smul, smul_eq_mul, energy_smul] at h
  refine lt_of_eq_of_lt ?_ h
  change 0 < energy X at hx
  change (trace X)^2 / energy X = 2*(a*trace X)-a^2*energy X
  unfold a
  field_simp
  ring

end
end ATG

import ATG.Coordinates
import ATG.SVD
import ATG.Square

/-! The two orientations of the singular grid in dimension three.
Exchanging the grid labels in both frames leaves the original operator fixed. -/

namespace ATG
open Matrix Finset
open scoped Kronecker
noncomputable section

theorem cross_mul_kronecker {ι : Type*} [Fintype ι] (C E W V : Matrix ι ι ℝ) :
    cross C E * (W ⊗ₖ V) = cross (C * V) (E * W) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [cross, kroneckerMap_apply, Matrix.mul_apply, of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm, Finset.sum_mul]
  apply sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro b _
  ring

namespace SmallCoordinates

abbrev I := Fin 3
abbrev Grid := I × I
abbrev Mat := Matrix I I ℝ
abbrev Big := Matrix Grid Grid ℝ

def err (c e : I → ℝ) (U W : Mat) : ℝ :=
  ∑ i, ∑ j, ((Uᵀ - diagonal c * W * diagonal e) i j)^2 / (1+(c i*e j)^2)

def weight (c e : I → ℝ) (U W : Mat) : ℝ :=
  ∑ i, ∑ j, W i j * U j i * (c i * e j / (1+(c i*e j)^2))

theorem err_add (c e : I → ℝ) (U W : Mat)
    (hU : Uᵀ * U = 1) (hW : Wᵀ * W = 1) :
    err c e U W + err e c W U = 6 - 4 * weight c e U W := by
  have hu : (∑ i, ∑ j, (U j i)^2) = 3 := by
    rw [sum_comm, ← energy_entries, energy, hU, trace_one]
    norm_num [I]
  have hw : (∑ i, ∑ j, (W i j)^2) = 3 := by
    rw [← energy_entries, energy, hW, trace_one]
    norm_num [I]
  rw [show (6:ℝ) = (∑ i, ∑ j, (U j i)^2) + (∑ i, ∑ j, (W i j)^2) by
      rw [hu,hw]; norm_num]
  unfold err weight
  conv_lhs => rhs; rw [sum_comm]
  simp only [← sum_add_distrib, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [sub_apply, sub_apply, transpose_apply, transpose_apply, Matrix.mul_diagonal,
      Matrix.mul_diagonal, diagonal_mul, diagonal_mul, mul_comm (e j) (c i)]
  have hd : 0 < 1+(c i*e j)^2 := by positivity
  field_simp
  ring

theorem oriented (c e : I → ℝ) (U W : Mat) (hU : Uᵀ * U = 1) (hW : Wᵀ * W = 1)
    (h : err c e U W ≤ err e c W U) :
    err c e U W ≤ 3 - 2*weight c e U W := by
  linarith only [h,err_add c e U W hU hW]

theorem weight_trace (f : Frame Grid) (c e : I → ℝ) (U W : Mat)
    (ht : ∀ a, f.t a = c a.1 * e a.2) (hv : f.V = cross W U) :
    trace f.N = weight c e U W := by
  rw [Frame.N, Frame.K, trace, Fintype.sum_prod_type]
  simp only [diag_apply, Matrix.mul_diagonal, Frame.k, ht, hv, cross, of_apply, weight]

theorem build (C E : Mat) (M : Big) (hr : M.rank ≤ 2)
    (L R : Big) (c e : I → ℝ) (U W : Mat)
    (hL : Lᵀ * L = 1) (hR : Rᵀ * R = 1)
    (hY : Lᵀ * cross C E * R = diagonal (fun a : Grid => c a.1 * e a.2))
    (hV : Lᵀ * R = cross W U)
    (hU : Uᵀ * U = 1) (hW : Wᵀ * W = 1)
    (hc : ∀ i, 0 ≤ c i) (he : ∀ i, 0 ≤ e i)
    (h : err c e U W ≤ err e c W U) :
    ∃ f : Frame Grid, (∀ a, f.t a = c a.1 * e a.2) ∧ f.V = cross W U ∧
      Uᵀ * U = 1 ∧ Wᵀ * W = 1 ∧ (∀ i, 0 ≤ c i) ∧ (∀ i, 0 ≤ e i) ∧
      f.P.trace = 2 ∧ err c e U W ≤ 3 - 2*f.N.trace ∧
      2*trace (M+cross C E) - energy (M+cross C E) ≤ 7-(3-2*f.N.trace)-energy f.Δ := by
  let X := Lᵀ * M * R
  have hX : X.rank ≤ 2 :=
    (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans hr)
  obtain ⟨P,hPt,hPP,hPX,htr⟩ := exists_complement X 2 hX (by decide)
  have hVt : (Lᵀ*R)ᵀ * (Lᵀ*R) = 1 := by
    rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc L,
        Matrix.mul_eq_one_comm.mp hL, Matrix.one_mul, hR]
  let f : Frame Grid := ⟨Lᵀ * R, P, fun a => c a.1 * e a.2, hVt,
    Matrix.mul_eq_one_comm.mp hVt, hPt, hPP, fun a => mul_nonneg (hc _) (he _)⟩
  have hf : f.P.trace = 2 := by simpa using htr
  refine ⟨f, fun _ => rfl, hV, hU, hW, hc, he, hf, ?_, ?_⟩
  · rw [weight_trace f c e U W (fun _ => rfl) hV]
    exact oriented c e U W hU hW h
  · have heq : f.V - (X+f.Y) = Lᵀ * (1-(M+cross C E)) * R := by
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_add, Matrix.sub_mul,
        Matrix.add_mul, hY]
      rfl
    have hp := f.projected X hPX
    rw [heq, energy_right (Matrix.mul_eq_one_comm.mp hR),
      energy_left (by rw [transpose_transpose, Matrix.mul_eq_one_comm.mp hL]),
      energy_shift, hf] at hp
    linarith only [hp]

end SmallCoordinates

open SmallCoordinates in
/-- The dimension-three projection bound with the better of the two
inverse errors. The second branch exchanges the labels of the two singular
indices in both bases, so it applies to the same M, C and E as the first. -/
theorem small_coordinates (C E : Matrix (Fin 3) (Fin 3) ℝ)
    (M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ) (hr : M.rank ≤ 2) :
    ∃ (f : Frame (Fin 3 × Fin 3)) (c e : Fin 3 → ℝ) (U W : Matrix (Fin 3) (Fin 3) ℝ),
      (∀ a, f.t a = c a.1 * e a.2) ∧ f.V = cross W U ∧
      Uᵀ * U = 1 ∧ Wᵀ * W = 1 ∧ (∀ i, 0 ≤ c i) ∧ (∀ i, 0 ≤ e i) ∧
      f.P.trace = 2 ∧
      (∑ i, ∑ j, ((Uᵀ - diagonal c * W * diagonal e) i j)^2 / (1+(c i*e j)^2)) ≤
        3 - 2*f.N.trace ∧
      2*trace (M+cross C E) - energy (M+cross C E) ≤ 7-(3-2*f.N.trace)-energy f.Δ := by
  obtain ⟨X,V,c,hX,hX',hV,_,hc,hCV⟩ := exists_real_svd C
  obtain ⟨Z,Y,e,hZ,hZ',hY,_,he,hEY⟩ := exists_real_svd E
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
  rcases le_total (err c e U W) (err e c W U) with h | h
  · let L := X ⊗ₖ Z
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
    obtain ⟨f,hf⟩ := build C E M hr L R c e U W hL hR hd hv hu hw hc he h
    exact ⟨f,c,e,U,W,hf⟩
  · let L := cross X Z
    let R := Y ⊗ₖ V
    have hL : Lᵀ * L = 1 := by
      unfold L
      rw [cross_transpose, cross_mul_cross, hZ, hX, one_kronecker_one]
    have hR : Rᵀ * R = 1 := by
      change (Yᵀ ⊗ₖ Vᵀ) * (Y ⊗ₖ V) = 1
      rw [← mul_kronecker_mul, hY, hV, one_kronecker_one]
    have hd : Lᵀ * cross C E * R = diagonal (fun a : Grid => e a.1 * c a.2) := by
      unfold L R
      rw [Matrix.mul_assoc, cross_mul_kronecker, hCV, hEY, cross_transpose, cross_mul_cross,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc Xᵀ, hZ, hX, Matrix.one_mul, Matrix.one_mul,
        diagonal_kronecker_diagonal]
    have hv : Lᵀ * R = cross U W := by
      unfold L R
      rw [cross_transpose, cross_mul_kronecker]
    obtain ⟨f,hf⟩ := build C E M hr L R e c W U hL hR hd hv hw hu he hc h
    exact ⟨f,e,c,W,U,hf⟩

end
end ATG

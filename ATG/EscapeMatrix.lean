import ATG.EscapeFrame

/-! Transfer the quantitative estimate from a product frame to the input
matrices. No compactness assumption on the factors is used here. -/

namespace ATG.Escape
open Matrix Finset SmallCoordinates
open scoped Kronecker
noncomputable section

theorem data (C E : Mat) (M : Big) (hr : M.rank ≤ 2) :
    ∃ (f : Frame Grid) (z : Factors f), trace f.P = 2 ∧
      energy (cross C E) = ∑ a, (f.t a)^2 ∧
      score (M+cross C E) ≤ 2*trace f.P + 2*trace f.N - energy f.Δ ∧
      (C.det = 0 → ∃ i, z.c i = 0) ∧ (E.det = 0 → ∃ i, z.e i = 0) := by
  obtain ⟨X,V,c,hX,hX',hV,hV',hc,hCV⟩ := exists_real_svd C
  obtain ⟨Z,Y,e,hZ,hZ',hY,hY',he,hEY⟩ := exists_real_svd E
  let U := Zᵀ * V
  let W := Xᵀ * Y
  let L := X ⊗ₖ Z
  let R := cross Y V
  let t (a : Grid) := c a.1 * e a.2
  have hu : Uᵀ * U = 1 := by
    unfold U
    rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc Z,
      hZ', Matrix.one_mul, hV]
  have hw : Wᵀ * W = 1 := by
    unfold W
    rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc X,
      hX', Matrix.one_mul, hY]
  have hLt : Lᵀ = Xᵀ ⊗ₖ Zᵀ := rfl
  have hL : Lᵀ * L = 1 := by
    rw [hLt]
    unfold L
    rw [← mul_kronecker_mul, hX, hZ, one_kronecker_one]
  have hR : Rᵀ * R = 1 := by
    unfold R
    rw [cross_transpose, cross_mul_cross, hV, hY, one_kronecker_one]
  have hd : Lᵀ * cross C E * R = diagonal t := by
    unfold R
    rw [Matrix.mul_assoc, cross_mul_cross, hCV, hEY, mul_kronecker_mul,
      diagonal_kronecker_diagonal, ← Matrix.mul_assoc, hL, Matrix.one_mul]
  have hv : Lᵀ * R = cross W U := by
    rw [hLt]
    exact kronecker_mul_cross Xᵀ Zᵀ Y V
  have hL' := Matrix.mul_eq_one_comm.mp hL
  have hR' := Matrix.mul_eq_one_comm.mp hR
  have hvt : (Lᵀ*R)ᵀ * (Lᵀ*R) = 1 := by
    rw [transpose_mul,transpose_transpose,Matrix.mul_assoc,← Matrix.mul_assoc L,
      hL',Matrix.one_mul,hR]
  have hM : (Lᵀ*M*R).rank ≤ 2 :=
    (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans hr)
  obtain ⟨P,hPt,hPP,hPM,htr⟩ := exists_complement (Lᵀ*M*R) 2 hM (by decide)
  let f : Frame Grid := ⟨Lᵀ*R,P,t,hvt,Matrix.mul_eq_one_comm.mp hvt,hPt,hPP,
    fun a => mul_nonneg (hc a.1) (he a.2)⟩
  let z : Factors f := ⟨c,e,U,W,fun _ => rfl,hv,hu,hw⟩
  have hleft : Lᵀᵀ*Lᵀ = 1 := by rw [transpose_transpose,hL']
  have hz (A B D : Mat) (v : I → ℝ) (hB : Bᵀ*B=1) (hv : A*D = B*diagonal v)
      (hdet : A.det = 0) : ∃ i, v i = 0 := by
    have h : Bᵀ*A*D = diagonal v := by
      rw [Matrix.mul_assoc, hv, ← Matrix.mul_assoc, hB, Matrix.one_mul]
    have h₀ := congrArg Matrix.det h
    rw [det_mul,det_mul,hdet,mul_zero,zero_mul,det_diagonal] at h₀
    obtain ⟨i,_,hi⟩ := Finset.prod_eq_zero_iff.mp h₀.symm
    exact ⟨i,hi⟩
  refine ⟨f,z,by simpa [f] using htr,?_,?_,hz C X V c hX hCV,hz E Z Y e hZ hEY⟩
  · rw [← energy_left hleft, ← energy_right hR', hd, energy, diagonal_transpose,
      diagonal_mul_diagonal, trace_diagonal]
    simp only [f, sq]
  · have he : Lᵀ * (1-(M+cross C E)) * R = f.V-(Lᵀ*M*R+f.Y) := by
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_add, Matrix.sub_mul, Matrix.add_mul, hd]
      rfl
    rw [score, ← energy_shift, ← energy_left hleft, ← energy_right hR', he]
    exact f.projected _ hPM

/-- Above a fixed Frobenius energy threshold, every admissible score has
an explicit upper bound tending to six. -/
theorem matrix_escape (C E : Mat) (M : Big) (hr : M.rank ≤ 2)
    {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1/100)
    (hbig : 9/(d^3)^2 < energy (cross C E)) :
    score (M+cross C E) ≤ 6+900*d := by
  obtain ⟨f,z,hf,hen,hs,_,_⟩ := data C E M hr
  have ha : ∃ a, 1 ≤ d^3 * f.t a := by
    by_contra! h
    have hk (a) : (f.t a)^2 ≤ 1/(d^3)^2 := by
      rw [le_div_iff₀ (by positivity), ← mul_pow, mul_comm]
      exact (pow_le_pow_left₀ (mul_nonneg (by positivity) (f.pos a)) (h a).le 2).trans_eq
        (one_pow 2)
    have hsum := sum_le_sum (s := univ) (fun a _ => hk a)
    rw [sum_const, nsmul_eq_mul, card_univ] at hsum
    norm_num [Grid,I] at hsum
    rw [div_eq_mul_inv] at hbig
    linarith only [hbig,hen,hsum]
  obtain ⟨a,ha⟩ := ha
  exact hs.trans (frame_escape z hf hd hd' ha)

end
end ATG.Escape

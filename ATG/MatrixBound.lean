import ATG.Sharp
import ATG.SVD
import ATG.Coordinates

/-! The sharp upper bounds from the original matrices and a rank budget. -/
namespace ATG
open Matrix
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def score (X : Matrix ι ι ℝ) := 2*trace X - energy X

/-- Joint numerical consequences of the projection square and the recombination.
No singular data, choice of bases or projections enter the hypotheses. -/
theorem matrix_certificate (C E : Matrix ι ι ℝ) (M : Matrix (ι × ι) (ι × ι) ℝ)
    (m : ℕ) (hr : M.rank ≤ m) (hm : m ≤ Fintype.card (ι × ι)) :
    ∃ w L : ℝ, 0 ≤ L ∧ score (M+cross C E) ≤ 2*(m:ℝ)+w-L ∧
      w^2-w ≤ 2*(m:ℝ)+46*L := by
  obtain ⟨L,R,P,t,hL,hL',hR,hR',hY,ht,hp,hv,hPt,hPP,hPM,htr⟩ :=
    coordinates C E M m hr hm (exists_real_svd C) (exists_real_svd E)
  have hv₁ : (Lᵀ*R)ᵀ*(Lᵀ*R) = 1 := by
    rw [transpose_mul,transpose_transpose,← Matrix.mul_assoc,Matrix.mul_assoc Rᵀ L,
      hL',Matrix.mul_one,hR]
  let f : Frame (ι × ι) := ⟨Lᵀ*R,P,t,hv₁,Matrix.mul_eq_one_comm.mp hv₁,hPt,hPP,ht⟩
  have htf : trace f.P = m := htr
  refine ⟨2*f.gain,energy f.Δ,energy_nonneg _,?_,?_⟩
  · have hleft : Lᵀᵀ*Lᵀ = 1 := by rw [transpose_transpose,hL']
    have he : Lᵀ * (1-(M+cross C E)) * R = f.V-(Lᵀ*M*R+f.Y) := by
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_add, Matrix.sub_mul,
        Matrix.add_mul,hY]
      rfl
    rw [score, ← energy_shift, ← energy_left hleft, ← energy_right hR', he]
    have h := f.projected (Lᵀ*M*R) hPM
    rw [htf] at h
    linarith only [h,f.trace_le_gain]
  · rw [← htf]
    exact f.envelope_data hp hv

theorem matrix_envelope (C E : Matrix ι ι ℝ) (M : Matrix (ι × ι) (ι × ι) ℝ)
    (m : ℕ) (hr : M.rank ≤ m) (hm : m ≤ Fintype.card (ι × ι)) :
    score (M+cross C E) ≤ envelope m := by
  obtain ⟨_,_,hl,hs,hw⟩ := matrix_certificate C E M m hr hm
  exact bound_all (Nat.cast_nonneg _) hl hs hw

theorem matrix_sharp (C E : Matrix ι ι ℝ) (M : Matrix (ι × ι) (ι × ι) ℝ)
    (m : ℕ) (hr : M.rank ≤ m) (hm : m ≤ Fintype.card (ι × ι)) (hlarge : 265 ≤ m) :
    score (M+cross C E) ≤ 2*(m:ℝ) + (1+Real.sqrt (1+8*(m:ℝ)))/2 := by
  obtain ⟨_,_,hl,hs,hw⟩ := matrix_certificate C E M m hr hm
  exact triangular_envelope (by exact_mod_cast hlarge) hl hs hw

end
end ATG

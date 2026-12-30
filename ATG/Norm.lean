import ATG.Commute

/-! Projection and diagonal contractions for the sharp norm bounds. -/

namespace ATG.Frame
open Matrix
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (f : Frame ι)

private theorem contract_J (X : Matrix ι ι ℝ) : energy (X*f.J) ≤ energy X := by
  apply energy_diagonal
  intro i
  linarith only [f.jsq i, f.hpos i]

private theorem contract_T (X : Matrix ι ι ℝ) : energy (X*f.T) ≤ energy X := by
  apply energy_diagonal
  intro i
  exact (f.usq i).trans_le (f.hle i)

theorem d_bound : energy f.D ≤ energy f.Δ := by
  rw [← f.ΔJ]
  exact f.contract_J f.Δ

/-- The terms linear in Δ have complementary left supports after
splitting the first two terms with P and Q. -/
theorem br_identity :
    f.B*f.R = f.Δ*(f.J*f.J) - f.P*f.Δ + f.Dᵀ*f.R := by
  have h₁ : f.Nᵀ*f.R = f.H*f.J := by
    rw [← f.RJ, transpose_mul, f.Jt, Matrix.mul_assoc, f.RR, f.HJ]
  have h₂ : f.N*f.J = f.R-f.R*f.H := by
    rw [← f.RJ, Matrix.mul_assoc, f.JJ, Matrix.mul_sub, Matrix.mul_one]
  have h₃ : f.A*f.R = f.R*f.H := by rw [A, Matrix.mul_assoc, f.RR]
  rw [B, Matrix.sub_mul, h₃, Matrix.sub_mul, Matrix.one_mul, ← Matrix.mul_assoc f.Δ,
      f.ΔJ, f.PΔ, D, transpose_add, transpose_sub, f.pt, f.Ht,
      Matrix.add_mul, Matrix.add_mul, h₂, h₁]
  noncomm_ring

private theorem split_bound :
    energy (f.Δ*(f.J*f.J) - f.P*f.Δ) ≤ energy f.Δ := by
  let X := f.Δ*(f.J*f.J) - f.P*f.Δ
  have hq : (1-f.P)*X = ((1-f.P)*f.Δ)*f.J*f.J := by
    have hp : (1-f.P)*f.P = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, f.pp, sub_self]
    unfold X
    rw [Matrix.mul_sub, ← Matrix.mul_assoc (1-f.P) f.P, hp, Matrix.zero_mul, sub_zero,
        Matrix.mul_assoc, Matrix.mul_assoc]
  have hp : f.P*X = -(f.P*f.Δ*f.T*f.T) := by
    unfold X
    rw [Matrix.mul_sub, ← Matrix.mul_assoc f.P f.P, f.pp,
      ← Matrix.mul_assoc f.P f.Δ, f.JJ, Matrix.mul_assoc (f.P*f.Δ), f.TT]
    noncomm_ring
  change energy X ≤ energy f.Δ
  rw [← energy_split f.pt f.pp X, hq, hp, energy_neg]
  exact (add_le_add ((f.contract_J _).trans (f.contract_J _))
      ((f.contract_T _).trans (f.contract_T _))).trans_eq (energy_split f.pt f.pp f.Δ)

/-- The first inequality in (4) after squaring both sides. -/
theorem br_bound : energy (f.B * f.R) ≤ 4 * energy f.Δ := by
  have hr : energy (f.Dᵀ * f.R) ≤ energy f.Δ := by
    rw [R, ← Matrix.mul_assoc]
    apply le_trans (f.contract_T _)
    rw [energy_right f.tv, energy_transpose]
    exact f.d_bound
  rw [f.br_identity]
  apply le_trans (energy_add_le _ _)
  linarith only [hr, f.split_bound]

theorem hB_bound : energy (f.H * f.B) ≤ 4^2 * energy f.Δ := by
  rw [← energy_transpose, transpose_mul, f.Bt, f.Ht, ← f.TT, ← Matrix.mul_assoc]
  apply le_trans (f.contract_T _)
  exact (by norm_num : (4:ℝ)^2 = 16).symm ▸ f.bt_bound f.br_bound f.d_bound

theorem bA_bound : energy (f.B * f.A) ≤ 2^2 * energy f.Δ := by
  rw [A, ← Matrix.mul_assoc, R, transpose_mul, f.Tt, ← Matrix.mul_assoc _ f.T,
      energy_right (show f.Vᵀ * f.Vᵀᵀ = 1 by rw [transpose_transpose, f.vt])]
  apply le_trans (f.contract_T _)
  norm_num
  exact f.br_bound

end
end ATG.Frame

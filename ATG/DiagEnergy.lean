import ATG.Lower

/-! Expand the projected score in the coordinate basis where C and E
are diagonal. No sparsity assumption on the ordinary correction is used. -/

namespace ATG.Diag
open Matrix Finset Lower
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem projected_gain {M P : Matrix ι ι ℝ} (hs : Pᵀ = P)
    (hp : P*P=P) (hf : P*M=M) (Y : Matrix ι ι ℝ) :
    score (M+Y) ≤ score Y + trace P - 2*trace (P*Y) + energy (P*Y) := by
  have he := energy_split hs hp (1 - (M+Y))
  have hr : (1-P)*(1-(M+Y)) = (1-P)*(1-Y) := by
    rw [Matrix.mul_sub, Matrix.mul_add, Matrix.sub_mul _ P M,
      Matrix.one_mul, hf, sub_self,zero_add,Matrix.mul_sub]
  rw [hr] at he
  have h₁ := energy_split hs hp (1-Y)
  rw [Matrix.mul_sub P, Matrix.mul_one, energy_sub, hs, ← Matrix.mul_assoc, hp,
    show energy P = trace P by rw [energy,hs,hp]] at h₁
  simp only [score,← energy_shift]
  linarith only [he,h₁,energy_nonneg (P*(1-(M+Y)))]

theorem twist_trace_left (v : ι × ι → ℝ) (P : Matrix (ι × ι) (ι × ι) ℝ) :
    trace (P * twist v) = ∑ a, v a * P a.swap a := by
  rw [trace_mul_comm, trace]
  apply sum_congr rfl
  intro a _
  rw [diag_apply,Matrix.mul_apply,sum_eq_single a.swap]
  · simp [twist]
  · intro b _ h
    simp [twist,Ne.symm h]
  · simp

theorem twist_sq (v : ι × ι → ℝ) :
    twist v * (twist v)ᵀ = diagonal (fun a => (v a)^2) := by
  ext a b
  rw [Matrix.mul_apply,sum_eq_single a.swap]
  · by_cases h : b=a
    · subst b; simp [twist,sq]
    · have hn : b.swap ≠ a.swap := fun e => h (by simpa using congrArg Prod.swap e)
      simp [twist,hn,Ne.symm h]
  · intro k _ h
    simp [twist,Ne.symm h]
  · simp

theorem twist_energy_left (v : ι × ι → ℝ) {P : Matrix (ι × ι) (ι × ι) ℝ}
    (hs : Pᵀ = P) (hp : P*P=P) :
    energy (P * twist v) = ∑ a, (v a)^2 * P a a := by
  rw [energy_projection hs hp, trace_mul_cycle, twist_sq, trace]
  simp only [diag_apply,diagonal_mul]

def contribution (P : Matrix (ι × ι) (ι × ι) ℝ) (c e : ι → ℝ) (i j : ι) : ℝ :=
  let x := c i * e j
  let p := P (i,j) (i,j)
  (-p) + 2*((if i=j then 1 else 0) - P (j,i) (i,j))*x - (1-p)*x^2

theorem diagonal_score {M P : Matrix (ι × ι) (ι × ι) ℝ}
    (hs : Pᵀ = P) (hp : P*P=P) (hf : P*M=M) (c e : ι → ℝ) :
    score (M+cross (diagonal c) (diagonal e)) ≤
      2*trace P + ∑ i, ∑ j, contribution P c e i j := by
  let v : ι × ι → ℝ := fun a => c a.1 * e a.2
  have hcross : cross (diagonal c) (diagonal e) = twist v := by
    ext a b
    exact diag_cross c e a b
  have hdiag : trace (twist v) = ∑ i, ∑ j, (if i=j then (1:ℝ) else 0)*v (i,j) := by
    rw [trace_twist]
    simp [ite_mul]
  rw [hcross]
  apply (projected_gain hs hp hf (twist v)).trans_eq
  rw [score, hdiag, energy_twist, twist_trace_left, twist_energy_left _ hs hp, trace]
  simp only [Fintype.sum_prod_type,diag_apply,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  simp only [contribution,v,Prod.swap_prod_mk]
  ring

end
end ATG.Diag

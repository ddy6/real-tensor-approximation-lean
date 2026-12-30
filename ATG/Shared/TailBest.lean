import ATG.Shared.StrictSpec
import Mathlib.Algebra.QuadraticDiscriminant

/-! The two independent variations of a diagonal tail at equality. -/
namespace ATG.Shared
open Matrix Head Compression
noncomputable section

private theorem tail_ceiling (f : HeadData) (hf : f.Good) (ht : f.Thin) (E : Three) :
    score (tail f 1 E) ≤ 1 + f.S.trace := by
  have hs : f.Pᵀ = f.P := by simp [HeadData.P]
  have hp : f.P * f.P = f.P := by
    rw [HeadData.P, Matrix.mul_assoc, ← Matrix.mul_assoc f.Xᵀ, hf.2.2.2.1, Matrix.one_mul]
  have he : unit 2 ⬝ᵥ unit 2 = 1 := by simp [unit]
  have hm : tailMat 1 = vecMulVec (unit 2) (unit 2) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [tailMat, vecMulVec, unit]
  have hv (k : I) (hk : k ≠ 2) : f.V k = 0 := by
    funext ⟨i,j⟩
    exact ht i k j.castSucc hk (Fin.castSucc_ne_last j)
  have hq : q f.S (unit 2) = f.S.trace := by
    simp [q, unit, HeadData.S, trace, mul_apply, Fin.sum_univ_three,
      hv 0 (by decide), hv 1 (by decide)]
  have h := Tail.cross_score_le hs hp he he E
  rw [tail_expansion f hf, hq, ← hm] at h
  exact h

private theorem tail_entry (f : HeadData) (d : Vec) (i : J) (k j : I) :
    (f.Xᵀ * cross (tailMat 1) (diagonal d)) i (k,j) =
      if j = 2 then f.X (2,k) i * d k else 0 := by
  simp [mul_apply, cross, Fintype.sum_prod_type, tailMat, diagonal_apply]
  fin_cases j <;> simp

private def eta (f : HeadData) :=
  1 - f.a^2 * norm2 (f.X (2,0)) - f.b^2 * norm2 (f.X (2,1))

open private projected_score from ATG.Shared.ScoreExpansion in
private theorem tail_eval (f : HeadData) (hf : f.Good) (hz : ∀ i, f.X (2,2) i = 0)
    (s c : ℝ) :
    score (tail f 1 (diagonal ![s*f.a,s*f.b,c])) =
      2*c - c^2 - 2*s*f.w 2 - s^2*eta f := by
  let d : Vec := ![s*f.a,s*f.b,c]
  let Y := cross (tailMat 1) (diagonal d)
  let U := f.Xᵀ * Y
  have hY : score Y = 2*c - c^2 - s^2 := by
    simp [Y, d, score, energy_entries, trace, cross, tailMat, Fintype.sum_prod_type,
      Fin.sum_univ_three]
    linear_combination -s^2 * hf.2.2.1
  have hU (i : J) (k j : I) :
      U i (k,j) = if j = 2 then f.X (2,k) i * d k else 0 := tail_entry f d i k j
  have hcor : trace (Uᵀ * U) - 2 * trace (f.X * U) =
      s^2 - 2*s*f.w 2 - s^2*eta f := by
    simp [trace, mul_apply, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two,
      hU, d, hz, eta, norm2, HeadData.w, HeadData.V, HeadData.m, mulVec, dotProduct,
      show (1 : J).castSucc = (1 : I) from rfl]
    ring
  change score ((1-f.P)*Y) = _
  rw [projected_score f hf.2.2.2.1, hY, hcor]
  ring

private theorem optimal_scale (w t e r : ℝ)
    (hub : ∀ s : ℝ, -2*s*w - s^2*e ≤ t) (heq : -2*r*w - r^2*e = t) :
    -r*w = t := by
  have hd : discrim e (2*(w+r*e)) 0 ≤ 0 := by
    apply discrim_le_zero
    intro x
    linarith only [hub (r+x), heq]
  rw [discrim, mul_zero, sub_zero] at hd
  have h := sq_eq_zero_iff.mp (hd.antisymm (sq_nonneg _))
  linear_combination heq + r/2 * h

theorem tail_best : TailBest := by
  intro f r γ hf ht hz heq
  have hscale : tailMat r = r • tailMat 1 := by
    rw [tailMat, tailMat, ← diagonal_smul]
    congr 1
    funext i
    fin_cases i <;> simp
  have hd : diagonal ![r*f.a,r*f.b,r*γ] = r • diagonal ![f.a,f.b,γ] := by
    rw [← diagonal_smul]
    congr 1
    funext i
    fin_cases i <;> simp
  have htail : tail f r (diagonal ![f.a,f.b,γ]) =
      tail f 1 (diagonal ![r*f.a,r*f.b,r*γ]) := by
    rw [tail, tail, hscale, hd]
    congr 1
    ext i j
    simp only [cross, of_apply, smul_apply, smul_eq_mul]
    ring
  rw [htail, tail_eval f hf hz] at heq
  have hub (s : ℝ) : -2*s*f.w 2 - s^2*eta f ≤ f.S.trace := by
    have h := tail_ceiling f hf ht (diagonal ![s*f.a,s*f.b,1])
    rw [tail_eval f hf hz] at h
    linarith only [h]
  have hc : r*γ = 1 := by
    apply sub_eq_zero.mp
    apply sq_eq_zero_iff.mp
    exact le_antisymm (by linarith only [heq, hub r]) (sq_nonneg _)
  rw [hc] at heq
  have hs := optimal_scale _ _ _ r hub (by linarith only [heq])
  exact ⟨hc, by linarith only [hc, hs]⟩

end
end ATG.Shared

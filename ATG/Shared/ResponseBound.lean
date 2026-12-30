import ATG.Shared.HeadSpec

/-! From the variational plane estimate to the first-column condition. -/
namespace ATG.Shared
open Matrix Head
noncomputable section

private theorem loss_nonneg (f : HeadData) (h : Vec) (hh : norm2 h = 1) :
    0 ≤ f.loss h := by
  apply sub_nonneg.mpr
  unfold q HeadData.S
  rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, trace_mul_comm]
  apply Finset.sum_le_sum
  intro i _
  have hcs : (f.Vᵀ i ⬝ᵥ h)^2 ≤ (f.Vᵀ i ⬝ᵥ f.Vᵀ i) * norm2 h := by
    simpa only [norm2, dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (f.Vᵀ i) h
  rw [hh, mul_one, sq] at hcs
  exact hcs

private theorem pivot (W : Three) (hw : W.IsHermitian) (l z : ℝ)
    (h : ∀ u v : ℝ, q W ![u,1,0] + q W ![v,0,1] ≤ 2+z+(1+l)*(u^2+v^2))
    (hd : 0 < 1+l-W 0 0) :
    W 1 1 + W 2 2 + (W 0 1 ^ 2 + W 0 2 ^ 2) / (1+l-W 0 0) ≤ 2+z := by
  let d := 1+l-W 0 0
  let u := W 0 1 / d
  let v := W 0 2 / d
  have ht : Wᵀ = W := by simpa only [conjTranspose_eq_transpose_of_trivial] using hw.eq
  have ht' (i : I) : W i 0 = W 0 i := congrFun (congrFun ht 0) i
  have hu : u*d = W 0 1 := div_mul_cancel₀ _ hd.ne'
  have hv : v*d = W 0 2 := div_mul_cancel₀ _ hd.ne'
  have he : (W 0 1 ^ 2 + W 0 2 ^ 2)/d = u*W 0 1+v*W 0 2 := by
    unfold u v
    ring
  change W 1 1 + W 2 2 + _ / d ≤ _
  rw [he]
  have hc := h u v
  simp [q, dotProduct, mulVec, Fin.sum_univ_three, ht' 1, ht' 2] at hc
  unfold d at hu hv
  linear_combination hc + u * hu + v * hv

theorem response_bound (update : Updated) (col : ColumnInput) : ResponseBound := by
  intro f hf h hh
  obtain ⟨hw,hc,ht,ha⟩ := update f hf
  have hb := hf.1
  have hab := hf.2.1
  have hs := hf.2.2.1
  have hl : f.b^2 ≤ 1/2 := by nlinarith
  apply trace_le_of_column_schur (sq_pos_of_pos hb) hl hw hc ht (loss_nonneg f h hh)
  apply pivot f.W hw.1
  intro u v
  obtain ⟨m,hm⟩ := (ha ![u,1,0]).2
  obtain ⟨n,hn⟩ := (ha ![v,0,1]).2
  rw [← hm, ← hn]
  exact col f hf h hh u v m n
end
end ATG.Shared

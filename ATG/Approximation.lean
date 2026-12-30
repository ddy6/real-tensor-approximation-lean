import ATG.Channels

/-! Statements in the original approximation notation. The infimum of the
squared residual need not be attained in order to use the identity. -/
namespace ATG
open Matrix
noncomputable section

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

def residuals (m : ℕ) : Set ℝ :=
  {r | ∃ (A B : Fin m → Matrix ι ι ℝ) (C E : Matrix ι ι ℝ),
    r = energy (1 - channelTensor A B C E)}

/-- The optimal score is the ambient dimension minus the infimum squared
error over the unnormalized tensor channels. -/
theorem F_eq_dim_sub_inf (m : ℕ) :
    F ι m = (Fintype.card ι : ℝ)^2 - sInf (residuals ι m) := by
  have h0 : BddBelow (residuals ι m) := by
    refine ⟨0,?_⟩
    rintro _ ⟨_,_,_,_,rfl⟩
    exact energy_nonneg _
  have hn : (residuals ι m).Nonempty := ⟨_,0,0,0,0,rfl⟩
  have he (X : Matrix (ι × ι) (ι × ι) ℝ) :
      score X = (Fintype.card ι : ℝ)^2 - energy (1-X) := by
    rw [score,← energy_shift,Fintype.card_prod,Nat.cast_mul,sq]
  apply le_antisymm
  · apply F_le
    intro C E M hr
    obtain ⟨A,B,h⟩ := (rank_iff_channels M m).mp hr
    have hx : M + cross C E = channelTensor A B C E := by
      ext ⟨i,j⟩ ⟨k,l⟩
      rw [add_apply,h]
      rfl
    rw [hx,he]
    exact sub_le_sub_left (csInf_le h0 ⟨A,B,C,E,rfl⟩) _
  · apply sub_le_comm.mp
    apply le_csInf hn
    rintro _ ⟨A,B,C,E,rfl⟩
    let M : Matrix (ι × ι) (ι × ι) ℝ := Matrix.of fun i j => ∑ s, A s i.1 i.2 * B s j.1 j.2
    have hr := (rank_iff_channels M m).mpr ⟨A,B,fun _ _ _ _ => rfl⟩
    have hh := score_le_F C E M hr
    rw [he] at hh
    exact sub_le_comm.mp hh

/-- The two-sided envelope below saturation, in one statement. -/
theorem F_interval (m : ℕ) (hm : m < Fintype.card ι * (Fintype.card ι - 1) / 2) :
    let a := Real.sqrt (2*(m:ℝ) + 1/4)
    let ρ := (1 + Real.sqrt (1+8*(m:ℝ)))/2
    2*(m:ℝ) + (⌊ρ⌋₊ : ℝ) ≤ F ι m ∧
      F ι m ≤ 2*(m:ℝ) + ρ + (max (23-a) 0)^2 / 46 := by
  have hc : m ≤ Fintype.card (ι × ι) := by
    rw [Fintype.card_prod]
    exact (show m ≤ Fintype.card ι * (Fintype.card ι - 1) by omega).trans
      (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  refine ⟨F_floor_lower m hm,?_⟩
  have hs : Real.sqrt (1+8*(m:ℝ)) = 2 * Real.sqrt (2*(m:ℝ)+1/4) := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    ring
  rw [hs, show (1 + 2 * Real.sqrt (2*(m:ℝ)+1/4))/2 =
    1/2 + Real.sqrt (2*(m:ℝ)+1/4) by ring]
  exact F_envelope hc

end
end ATG

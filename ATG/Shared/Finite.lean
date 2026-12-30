import ATG.Shared.Unrestricted

/-! Strict finite score bounds carry over to the original channel objectives. -/
namespace ATG.Shared
open Matrix Head

def FiniteStrict : Prop := ∀ (C E : Three) (M : Big), M.rank ≤ 2 → score (M + cross C E) < 6

/-- Rescaling a nonzero channel tensor realizes its ratio as a finite score. -/
theorem ratios_strict (strict : FiniteStrict) :
    ∀ r ∈ channelRatios (Fin 3) 2, r < 6 := by
  rw [← ratios_eq_channelRatios]
  rintro _ ⟨C,E,M,hr,hn,rfl⟩
  let X := M + cross C E
  let a := trace X / energy X
  have hx : 0 < energy X := energy_positive hn
  have hr' : (a • M).rank ≤ 2 := by
    rw [show a • M = (a • (1 : Big)) * M by rw [Matrix.smul_mul, Matrix.one_mul]]
    exact (rank_mul_le_right _ _).trans hr
  have hs := strict (a • C) E (a • M) hr'
  have hcross : cross (a • C) E = a • cross C E := by
    ext i j
    simp [cross, mul_assoc]
  rw [hcross, ← smul_add, score, trace_smul, smul_eq_mul, energy_smul] at hs
  refine lt_of_eq_of_lt ?_ hs
  change (trace X)^2 / energy X = 2 * (a * trace X) - a^2 * energy X
  unfold a
  field_simp
  ring

/-- Each finite choice of the factors has squared residual strictly above three. -/
theorem residuals_strict (strict : FiniteStrict) :
    ∀ r ∈ residuals (Fin 3) 2, 3 < r := by
  rintro _ ⟨A,B,C,E,rfl⟩
  let M : Big := Matrix.of fun i j => ∑ s, A s i.1 i.2 * B s j.1 j.2
  have hr := (rank_iff_channels M 2).mpr ⟨A,B,fun _ _ _ _ => rfl⟩
  have hs := strict C E M hr
  rw [score, ← energy_shift] at hs
  norm_num [Grid, I] at hs
  change 3 < energy (1 - (M + cross C E))
  linarith only [hs]

end ATG.Shared

import ATG.Shared.StrictSpec
import ATG.Shared.StrictColumn

/-! The loss and trace constraints must both saturate. -/
namespace ATG.Shared
open Matrix Head
open private loss_nonneg pivot from ATG.Shared.ResponseBound in
open private one_output from ATG.Shared.NormalHead in

theorem level_bound : LevelBound := by
  intro f E h hf hh best
  obtain ⟨hw,hc,ht,hv⟩ := shared_update f hf
  have hb := hf.1
  have hab := hf.2.1
  have hs := hf.2.2.1
  have hl : f.b^2 ≤ 1/2 := by nlinarith
  refine column_saturation (sq_pos_of_pos hb) hl hw hc ht (loss_nonneg f h hh) ?_ ?_
  · have hd : 0 ≤ (cap (f.b^2)-f.W) 0 0 := by simpa using hc.2 (Pi.single (0 : I) 1)
    have hd' : 0 ≤ 1+f.b^2-f.W 0 0 := by
      simp [cap, weight, two_smul] at hd
      linarith
    rcases hd'.eq_or_lt with hz | hp
    · exact column_of_zero_pivot hc hz.symm _
    apply (column_iff_schur hw.1 hp).mpr
    refine pivot f.W hw.1 _ _ ?_ hp
    intro u v
    obtain ⟨m,hm⟩ := (hv ![u,1,0]).2
    obtain ⟨n,hn⟩ := (hv ![v,0,1]).2
    rw [← hm, ← hn]
    exact shared_column f hf h hh u v m n
  have hr := response_form f.a f.b f.W hb hab hs hw hc
  let R := response (f.b^2) f.W
  have hu (i : I) : q R (unit i) = R i i := by simp [q, unit]
  have he : score ((1-f.P)*cross f.dx E) ≤ 1-f.S.trace+trace R := by
    rw [score_expansion f hf E]
    apply add_le_add_left
    apply Finset.sum_le_sum
    intro i _
    rw [diag_apply, ← hu]
    exact one_output f (fun x => (hv x).1) hr (unit i) (f.dx *ᵥ unit i - Eᵀ i)
  unfold HeadData.Best at best
  change 2+(f.S.trace-q f.S h) ≤ R.trace
  linarith only [he,best]
end ATG.Shared

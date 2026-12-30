import ATG.AngleFinal
import ATG.PlaneEnergy
import ATG.PlaneTestAngle
import ATG.SmallBase
import ATG.ThreeLower

/-! The two-regime skew-plane certificate, including the degenerate cases. -/
namespace ATG
open Matrix Finset PTest
noncomputable section

theorem matrix_small (C E : Matrix (Fin 3) (Fin 3) ℝ)
    (M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ) (hr : M.rank ≤ 2) :
    score (M+cross C E) ≤ 61507/10000 := by
  obtain ⟨f,c,e,U,W,ht,hv,hU,hW,hc,he,htr,hmismatch,hs⟩ := small_coordinates C E M hr
  refine le_trans hs ?_
  by_cases hc' : ∀ i, 0 < c i
  · by_cases he' : ∀ j, 0 < e j
    · obtain ⟨x,y,z,hx,hy,hxy,hcx,hl,hu,_,henergy⟩ :=
        plane_loss f c e U W ht hv hU hc' htr
      obtain ⟨hp,hq,_,hρ,hxx,hyy,hjoint⟩ := overlap_data c e U W x y hc' he' hU hW hx hy hcx
      have hd : Angle.Data (z^2*N c y) (p2 c e U x) (p2 c e U y)
          (val c e U W x) (val c e U W y) (rho e U x y) (3-2*f.N.trace) (energy f.Δ) :=
        ⟨hl,hu,hp,hq,hρ,hxx,hyy,hjoint,
          (fun k l => (delta_test c e U W x y hU hx hy hxy hcx k l).trans hmismatch),henergy⟩
      have h := Angle.certified hd
      unfold Angle.target at h
      linarith only [h]
    · push Not at he'
      obtain ⟨j,hj⟩ := he'
      linarith only [zero_col f c e U W ht hv hU hW j (le_antisymm hj (he j)),
        energy_nonneg f.Δ]
  · push Not at hc'
    obtain ⟨i,hi⟩ := hc'
    linarith only [zero_row f c e U W ht hv hU hW i (le_antisymm hi (hc i)),
      energy_nonneg f.Δ]

theorem F_three : 6 ≤ F (Fin 3) 2 ∧ F (Fin 3) 2 ≤ 61507/10000 :=
  ⟨small_lower, F_le matrix_small⟩

end
end ATG

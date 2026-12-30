import ATG.EscapeCompact

/-! Compactness and attainment for the three-dimensional problem. -/
namespace ATG
open Matrix Finset SmallCoordinates
noncomputable section
namespace Escape

/-- Superlevel sets retain both matrix terms but forget the arbitrary
rescaling of the two small factors. -/
def pairs (b : ℝ) : Set (Big × Big) :=
  {p | p.1.rank ≤ 2 ∧ (∃ C E : Mat, p.2 = cross C E) ∧ b ≤ score (p.1 + p.2)}

abbrev Bundle := (Big × Big) × (Mat × Mat)

def forget (x : Bundle) : Big × Big := (x.1.1, cross x.2.1 x.2.2)

def feasible (b : ℝ) : Set Bundle :=
  {x | x.1.2*x.1.2 = x.1.2} ∩ {x | x.1.2*x.1.1 = x.1.1} ∩
  {x | trace x.1.2 = 2} ∩ {x | b ≤ score ((forget x).1 + (forget x).2)}

def box (B : ℝ) : Set Bundle :=
  (ball Grid (72+2*B) ×ˢ ball Grid 2) ×ˢ (ball I 1 ×ˢ ball I B)

theorem forget_cont : Continuous forget := by
  apply Continuous.prodMk continuous_fst.fst
  apply continuous_matrix
  intro a b
  exact ((continuous_snd.fst).matrix_elem a.1 b.2).mul
    ((continuous_snd.snd).matrix_elem a.2 b.1)

theorem objective_cont : Continuous (fun p : Big × Big => score (p.1 + p.2)) := by
  have hc : Continuous (fun p : Big × Big => p.1 + p.2) := continuous_fst.add continuous_snd
  exact (continuous_const.mul hc.matrix_trace).sub
    (hc.matrix_transpose.matrix_mul hc).matrix_trace

theorem feasible_closed (b : ℝ) : IsClosed (feasible b) := by
  have hp : Continuous (fun x : Bundle => x.1.2) := continuous_fst.snd
  have hm : Continuous (fun x : Bundle => x.1.1) := continuous_fst.fst
  exact (((isClosed_eq (hp.matrix_mul hp) hp).inter
    (isClosed_eq (hp.matrix_mul hm) hm)).inter
    (isClosed_eq hp.matrix_trace continuous_const)).inter
    (isClosed_le continuous_const (objective_cont.comp forget_cont))

theorem box_compact (B : ℝ) : IsCompact (box B) :=
  ((ball_compact Grid _).prod (ball_compact Grid _)).prod
    ((ball_compact I _).prod (ball_compact I _))

theorem pairs_image {b B : ℝ} (hb : 6 < b) (hB : ∀ p ∈ pairs b, energy p.2 ≤ B) :
    pairs b = forget '' (box B ∩ feasible b) := by
  apply Set.Subset.antisymm
  · intro p hp
    have hy := hB p hp
    rcases p with ⟨M,Y⟩
    rcases hp with ⟨hr,⟨C,E,hY⟩,hs⟩
    change Y = cross C E at hY
    change b ≤ score (M+Y) at hs
    change energy Y ≤ B at hy
    subst Y
    obtain ⟨A,D,hA,hD,he⟩ := normalize C E hy
    obtain ⟨P,hPt,hPP,hPM,htr⟩ := exists_complement M 2 hr (by decide)
    have hm := ordinary_bound M _ hy (hb.le.trans hs)
    have hp' : energy P ≤ 2 := by
      rw [energy, hPt, hPP, htr]; norm_num
    refine ⟨((M,P),(A,D)),⟨⟨⟨hm,hp'⟩,hA,hD⟩,⟨⟨hPP,hPM⟩,?_⟩,?_⟩,?_⟩
    · simpa using htr
    · simpa [forget,he] using hs
    · simp [forget,he]
  · rintro _ ⟨x,⟨_,⟨⟨hPP,hPM⟩,htr⟩,hs⟩,rfl⟩
    exact ⟨rank_of_projected hPP hPM htr, ⟨x.2.1,x.2.2,rfl⟩,hs⟩

end Escape
open Escape

/-- A uniform bound on the crossed term at every fixed positive score gap. -/
theorem bounded_above_six {b : ℝ} (hb : 6 < b) :
    ∃ B : ℝ, ∀ p ∈ pairs b, energy p.2 ≤ B := by
  let d := min (1/100 : ℝ) ((b-6)/1000)
  have hd : 0 < d := lt_min (by norm_num) (by linarith)
  have hd' : d ≤ 1/100 := min_le_left _ _
  have hh : 6 + 900*d < b := by
    linarith only [hd,show d ≤ (b-6)/1000 from min_le_right _ _]
  refine ⟨9/(d^3)^2, ?_⟩
  rintro ⟨M,Y⟩ ⟨hr,⟨C,E,hY⟩,hs⟩
  change Y = cross C E at hY
  change b ≤ score (M+Y) at hs
  subst Y
  by_contra! h
  exact (not_le.mpr hh) (hs.trans (matrix_escape C E M hr hd hd' h))

/-- Divergence of the crossed energy forces every strict score threshold
above six to be missed eventually. -/
theorem escape_sequence (C E : ℕ → Mat) (M : ℕ → Big) (hr : ∀ n, (M n).rank ≤ 2)
    (hlim : Filter.Tendsto (fun n => energy (cross (C n) (E n))) Filter.atTop Filter.atTop)
    {b : ℝ} (hb : 6 < b) :
    Filter.Eventually (fun n => score (M n + cross (C n) (E n)) < b) Filter.atTop := by
  obtain ⟨B,hB⟩ := bounded_above_six hb
  have hev : Filter.Eventually (fun n => B < energy (cross (C n) (E n))) Filter.atTop :=
    hlim.eventually (Filter.eventually_gt_atTop B)
  refine hev.mono ?_
  intro n hn
  refine lt_of_not_ge ?_
  intro hs
  have hp : (M n, cross (C n) (E n)) ∈ pairs b :=
    ⟨hr n, ⟨C n,E n,rfl⟩, hs⟩
  exact (not_le.mpr hn) (hB (M n, cross (C n) (E n)) hp)

/-- Each superlevel set strictly above six is compact. -/
theorem compact_above_six {b : ℝ} (hb : 6 < b) : IsCompact (pairs b) := by
  obtain ⟨B,hB⟩ := bounded_above_six hb
  rw [pairs_image hb hB]
  exact ((box_compact B).inter_right (feasible_closed b)).image forget_cont

/-- Any strict improvement over six forces attainment by finite matrices. -/
theorem attainment_above_six (h : 6 < F (Fin 3) 2) :
    ∃ (C E : Mat) (M : Big), M.rank ≤ 2 ∧ score (M + cross C E) = F (Fin 3) 2 := by
  obtain ⟨b,hb,hb'⟩ := exists_between h
  have hz : (scores I 2).Nonempty := ⟨_,0,0,0,by simp,rfl⟩
  obtain ⟨s,⟨C,E,M,hr,rfl⟩,hs⟩ := exists_lt_of_lt_csSup hz hb'
  have hp : (pairs b).Nonempty := ⟨(M,cross C E),hr,⟨C,E,rfl⟩,hs.le⟩
  obtain ⟨p, hmem, hmax⟩ := (compact_above_six hb).exists_isMaxOn hp objective_cont.continuousOn
  obtain ⟨hpr,⟨C',E',hY⟩,hp'⟩ := hmem
  refine ⟨C',E',p.1,hpr,le_antisymm (score_le_F _ _ _ hpr) ?_⟩
  rw [← hY]
  apply F_le
  intro A D X hX
  rcases le_total (score (X+cross A D)) b with hlo|hhi
  · exact hlo.trans hp'
  · exact hmax (show (X,cross A D) ∈ pairs b from ⟨hX,⟨A,D,rfl⟩,hhi⟩)

end
end ATG

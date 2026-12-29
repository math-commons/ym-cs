import DualStep

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.TwoFields
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape} {J : Type}

open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.Degrees YMCS.RootCount
open MeasureTheory YMCS.Vertices YMCS.PatchLaw YMCS.Occurrence
variable {m H C : ℝ} (s : Scale l m H) (q : J → Point (fine l M) 1)
variable (G : Source l M J) {P : Parameters}

open YMCS.AnalyticHistory YMCS.OutputRow YMCS.Ward YMCS.Ward.Link
variable [LinearOrder (Free l M)] (μ : Measure Colour.Triple)
    (T : J → Series (Link.Letter M)) (det : Family M)
    {r ρ L : ℝ} (hr : 0 < r) (B : Domain M)

def coordinates (j : Link.Letter M) : Series (Link.Letter M) :=
  atom (Finsupp.single j 1) 1

def corners (l : ℕ+) (M : Shape) (j : Link.Letter M) := locate (start l (tail j))

omit [LinearOrder (Free l M)] in
theorem unit_coordinates (M : Shape) : readsOne (corners l M) coordinates hr := by
  intro j
  have e : projectPoint l (corners l M j) = locate (tail j) := by
    change locate (parent l M (start l _)) = _
    rw [parent_start]
  rw [coordinates,atomCost,norm_one,mul_one,e]
  simp [w]

omit [LinearOrder (Free l M)] in
lemma read_coordinate (u : InputValue M) (j : Link.Letter M) :
    evaluate u (coordinates j) = u.atM (Finsupp.single j 1) := by
  exact (basis_eval u _ (1:ℂ)).trans (mul_one _)

/-- Choose all high parameters before the periods and the
background alphabet. The support price and mass assigned to one
cell are bounded with the same parameters for each use. -/
theorem parameters :
    ∃ δ₀ ε : ℝ, 0 < δ₀ ∧ 0 < ε ∧
    ∀ {t δ : ℝ}, 0 < t → t ≤ ε → t ≤ δ → δ ≤ δ₀ →
    ∃ P, Tuning s C P ∧ P.t = t ∧ P.δ = δ ∧ P.u = δ₀ ∧ P.t ≤ packCut l P.u := by
  have y := cutoff_pos s C
  refine ⟨cutoff s C,min (cutoff s C/2) (packCut l (cutoff s C)),y,
    lt_min (half_pos y) (pack_pos l y),?_⟩
  intro t δ tp h u z
  obtain ⟨a,b⟩ := le_min_iff.mp h
  obtain ⟨P,v,d,e,f⟩ := tuning s tp u z (by linarith)
  exact ⟨P,v,d,e,f,by rwa [d,f]⟩

end
end YMCS.Torus.Vacuum.Slice.TwoFields

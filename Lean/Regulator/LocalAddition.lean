import WindowHistory
open Filter Finset Topology
open scoped Classical
namespace YMCS.AnalyticHistory
open AbsoluteComposition SpatialCost AbsoluteSeries RowSubstitution
open Ward Ward.Path Ward.Link Torus Torus.Cells OutputRow
noncomputable section

structure Addition (M : Shape) where
  rows : Family M
  removed : ℂ
  factor : InputValue M → ℂ

variable {s ρ K L : ℝ} {H M : Shape}

def Supplies (hs : 0 < s) (ρ K L : ℝ) (S : Map H M) (g : Family H → Addition M) :=
  ∀ x, fits hs x K → ∀ D, Invariant D ρ x →
    ∃ E, Tracks D E ρ S ∧
      IntegralRow hs ρ L (g x).rows (g x).removed (g x).factor ∧
      Invariant E ρ (g x).rows

def outputDomain (hs : 0 < s) (ρ L : ℝ) (S : Map H M) (f : Addition M)
    (D : Domain H) : Domain M :=
  if h : ∃ E, Tracks D E ρ S ∧ IntegralRow hs ρ L f.rows f.removed f.factor ∧ Invariant E ρ f.rows
  then h.choose else ⟨Set.univ,Filter.univ_mem⟩

theorem Supplies.choose {hs : 0 < s} {S : Map H M} {g : Family H → Addition M}
    (a : Supplies hs ρ K L S g) {x} (h : fits hs x K) {D} (d : Invariant D ρ x) :
    let E := outputDomain hs ρ L S (g x) D
    Tracks D E ρ S ∧ IntegralRow hs ρ L (g x).rows (g x).removed (g x).factor ∧
      Invariant E ρ (g x).rows := by
  have r := a x h D d
  dsimp only [outputDomain]
  rw [dif_pos r]
  exact r.choose_spec

end
end YMCS.AnalyticHistory

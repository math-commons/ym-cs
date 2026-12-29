import LoopTimeChargeOutcome
/-!
# Unconditional winding limits on the tower and compatibility with the joint law
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Charge
open scoped NNReal InnerProductSpace
open Grid (Data)
open History
open Polynomial
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (A : Model S E)

open Bath
def family (j : Index) (_ : ℕ) := Spatial.winding (Bath.cube j.2 j.1) 1

theorem actual_examples (k : ℕ) :
    ∃ (u : Ultrafilter Index) (Q : ProbabilityMeasure TraceBox) (F : Grid.Data)
      (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (B : Model F H),
      (u : Filter Index) ≤ tower ∧
      Bath.EqualTime (experiment family) k u Q ∧
      (experiment family).HasLimit u k F ∧ Outcome B 0 k := by
  let u := Ultrafilter.of tower
  have l : (u : Filter Index) ≤ tower := Ultrafilter.of_le tower
  have g := Tile.growth family
  have d : (experiment family).Grows u :=
    ⟨g.even.filter_mono l,g.thermal.filter_mono l,g.pos.filter_mono l,
      g.fine.mono_left l,g.long.mono_left l⟩
  obtain ⟨Q,b⟩ := Bath.equal_time d k
  obtain ⟨F,h⟩ := Bath.limit_exists d k
  obtain ⟨H,r,s,t,⟨B⟩⟩ := h.euclidean.reconstruct
  exact ⟨u,Q,F,H,r,s,t,B,l,b,h,cubic_outcome B h (Eventually.of_forall fun _ => rfl)
    (series_cubic _ _ _)⟩

theorem matched_law {k i : ℕ} {Q : ProbabilityMeasure TraceBox} {μ : ℝ}
    {u : Ultrafilter Index} {C : Bath.Family} (h : Law k μ u C Q S)
    (p : ∀ᶠ j in (u : Filter Index), C j i = family j i) :
    Outcome A i k :=
  cubic_outcome A h.timed p (series_cubic _ _ _)

end Charge

#print axioms Charge.actual_examples
#print axioms Charge.matched_law

end YMCS.Torus.WilsonLoop.Time

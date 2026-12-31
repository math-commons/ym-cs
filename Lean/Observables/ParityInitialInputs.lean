import ParityInitialResponse
import ParityRelay
/-!
# No mixed incoming marks at the initial frame
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Vacuum Torus.Cells Torus.Vacuum.Slice
open Torus.Vacuum.Slice.Continuation Torus.Vacuum.Comparison
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.MarkedIntegral (Bounded)
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.HighForm.Series Real
open YMCS.SignedCover.TiltDisk

namespace Carry
variable {l : ℕ+} {τ : ℝ} {p : Setup l τ 1}
open Cluster PairStep PairStep.Inherited YMCS.Curvature.Scales
variable {r : Rule p} {X : Locations 2} {z ρ : ℝ} {initial : Frame r X z → Prop}
  {P : Controls} {s : Sample} {h : History 1 P z s}
open YMCS.Curvature.Block YMCS.Curvature.Block.Matching
open Torus.ParityClover.Bare
local notation "Roll" => YMCS.Curvature.Block.Route
open Torus.Prediction
open Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Moving
open Torus.ParityClover
variable {N : Shape} {α : ℝ}

namespace Linked
variable (t : Linked r X ρ initial h)

lemma initial_prior (e : t.Empty) :
    (t.priorBond 0).ψ = fun _ => 0 := by
  have cast {f g : Frame r X z} (a : f = g) (x : RealBond g) (z : x.ψ = fun _ => 0) :
      (RealBond.move a.symm x).ψ = fun _ => 0 := by
    subst g
    exact z
  apply cast (t.before 0)
  change evenPart (t.frame 0).state.ψ = _
  rw [show (t.frame 0).state.ψ = _ from e]
  funext U
  simp [evenPart]

lemma initial_reference (j : Fin 2) :
    (t.onInput 0).φ j = evenPart ((t.edge 0).d.φ j) := by
  have cast {f g : Frame r X z} (a : f = g) (x : Reference g)
      (e : x.φ j = evenPart (g.state.φ j)) :
      (Reference.move a.symm x).φ j = evenPart (f.state.φ j) := by
    subst g
    exact e
  exact cast (t.before 0) t.startRef rfl

lemma initial_mixed (j : Fin 2)
    (c : ∀ U V, (((t.edge 0).d.φ j) U).im = (((t.edge 0).d.φ j) V).im) :
    ∀ U V, (t.tests 0).ref.δ j U = (t.tests 0).ref.δ j V := by
  intro U V
  change (t.edge 0).d.φ j U - (t.onInput 0).φ j U =
    (t.edge 0).d.φ j V - (t.onInput 0).φ j V
  rw [t.initial_reference]
  apply Complex.ext <;> simp [evenPart,c U V]

#print axioms initial_prior
#print axioms initial_reference
#print axioms initial_mixed
end Linked
end Carry
end YMCS.Marked.XJ.Match.Compatible

namespace YMCS.Torus.ParityClover.Grid
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked YMCS.Marked.XJ.Match YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open Compatible.Carry
variable {l : ℕ+} {τ : ℝ} {g L : ℝ}

open YMCS.Curvature.Block.Matching Cluster
variable {S : LadderScheme l τ 1} {r : Rule S.setup} {hL : 0 < L}
    {P : Controls} {v : ℕ+} {u w b : ℕ}
namespace Aligned
variable (A : Aligned S r hL g v P u w) (t : A.Path)

theorem initial_constant (j : Fin 2) :
    ∀ U V, (t.tests 0).ref.δ j U = (t.tests 0).ref.δ j V := by
  apply t.initial_mixed
  have a : (t.edge 0).first = t.frame 0 := t.before 0
  have k : ∀ U V, ((t.frame 0).state.φ j U).im = ((t.frame 0).state.φ j V).im := by
    rw [t.start.2 j]
    exact initial_real _ _ _ _ _ _
  rw [← a] at k
  exact k

#print axioms initial_constant
end Aligned
end YMCS.Torus.ParityClover.Grid
end

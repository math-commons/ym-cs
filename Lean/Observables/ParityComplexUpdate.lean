import ParityComplexMean
/-!
# Conditional Gaussian expression for the complete signed update on the unit box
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
open Torus.WilsonLoop.Marked Torus.WilsonLoop.Marked.Ball
open ScoreRows
open Torus.WilsonLoop.Marked.Ray
open ScoreRows.Propagation
namespace Retained
variable {s : PairStep 1} {a : Inherited s} (v : Resolution a)
    {C : Schur.Cov (Cells.fine s.l s.M)} (old : Solved s.τ _ s.β C s.A)
    (ht : 0 < s.τ) (T : CoreForm s.E s.p.t 0)
    (u : AngleSlot s.M → ℝ) (Y : Modes s.l s.M) (i : Fin 2)

open YMCS.Curvature.Jet Torus.ParityClover.Flow
variable (hu : disk (atLow u)) (hy : Y ∈ Gibbs.box (Free s.l s.M) (s.p.ε/s.ε))
    {b : ℝ} (a₀ : s.TestField i (s.φ i) b)

open YMCS.Degrees PairStep.Inherited.Resolution
variable (d : Propagation.Box u)

open Phase
variable {p₀ : PairStep.Split a} (q : p₀.Terms) (shared : q.Shared)
    {f g h : Fields (Cells.fine s.l s.M) → ℝ} (e : MeasuresPhase s.laws.a h)
    (m : ReferenceLead (p₀.ref.g 0) f α) (n : ReferenceLead (p₀.ref.g 1) g α)


def scalarResponse (p : PairStep.Split a) (α : ℝ) (h f g : Fields (Cells.fine s.l s.M) → ℝ) :=
  bondResponse T u p h + (referenceResponse T u p α h f g + mixedResponse T u p)

def scalarTail (p : PairStep.Split a) := s.passedCost p.bond p.smallBond + pairTail p

include d old ht e in
theorem bond_split (p : PairStep.Split a) (common : s.HasCommon) :
    WithinMean (Retained.markProbe s (a.field 0) u) (bondResponse T u p h)
      (s.passedCost p.bond p.smallBond) := by
  have x := (reference_mean old ht T u d e p common).add (residual_mean u d p)
  simp only [add_zero,meanBudget,PairStep.passedCost,pow_one] at x ⊢
  refine x.congr ?_
  intro t
  have r (V) : meanChange s (a.field 0) V =
      meanChange s p.prior V + meanChange s (fun U => a.field 0 U - p.prior U) V := by
    have y := s.conditional_add V p.carry.valid.1 p.inherited.valid.1
    rw [show (fun U => p.prior U + (a.field 0 U - p.prior U)) = a.field 0 from
      funext fun U => add_sub_cancel _ _] at y
    unfold meanChange
    rw [y]
    ring
  simp only [Retained.markProbe,r,Probe.second,← Complex.add_im]
  congr 1
  ring

def produced (a : Inherited s) (V : Field s.M) :=
  meanChange s (a.field 0) V + s.covariance V

def producedProbe (a : Inherited s) (u : AngleSlot s.M → ℝ) (t : ℝ) :=
  (Probe.second (fun r : ℝ => produced a (expPoint s.p.t (r • u))) t).im

include old ht d shared e m n in
theorem produced_split (common : s.HasCommon) :
    WithinMean (producedProbe a u) (scalarResponse T u p₀ α h f g) (scalarTail p₀) := by
  have x := (bond_split old ht T u d e p₀ common).add
    (direct_split old ht T u d q shared e m n)
  refine x.congr ?_
  intro t
  simp only [Retained.markProbe,directProbe,producedProbe,produced,Probe.second,← Complex.add_im]
  congr 1
  ring

#print axioms bond_split
#print axioms produced_split
end Retained
end Carry
end YMCS.Marked.XJ.Match.Compatible
end

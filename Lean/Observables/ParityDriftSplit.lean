import ParityDriftRemainder
/-!
# Splitting the true generated mark on a common signed conditional law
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
    (u : AngleSlot s.M → ℝ) (Y : Modes s.l s.M)
open scoped ContDiff
open Torus.Vacuum.Germ
open Phase
local notation "phaseOf" => YMCS.Torus.ParityClover.Bare.turn
local notation "physicalSource" => YMCS.Torus.Vacuum.Slice.Continuation.response
variable {f : Fields (Cells.fine s.l s.M) → ℝ} (e : MeasuresPhase s.laws.a f)
variable (c : v.Shared) (hu : Propagation.Box u)
    (hy : Y ∈ Gibbs.box (Free s.l s.M) (s.p.ε/s.ε))
open YMCS.Curvature.Jet Flow Drift

open YMCS.Degrees
variable (i : Fin 2)
variable {d : PairStep.Split a} (q : d.Terms) (shared : q.Shared)
    {g : Fields (Cells.fine s.l s.M) → ℝ} (b : ReferenceLead (d.ref.g i) g α)
open PairStep.Inherited.Resolution

def ChargedMean (s : PairStep 1) (i : Fin 2) (b : ℝ) (N : ℕ)
    (F : Series (AngleSlot s.M)) :=
  degreePart 2 F = F ∧ SpatialCost.cost (meanPrice s (s.q i)) F ≤
    meanBudget s (Carry.weight b) N

def markProbe (s : PairStep 1) (f : s.InputField) (u : AngleSlot s.M → ℝ) (t : ℝ) :=
  (Probe.second (fun r : ℝ => meanChange s f (expPoint s.p.t (r • u))) t).im

include q in
theorem small_probe :
    ∃ R : Series (AngleSlot s.M), ChargedMean s i d.smallLeaf 1 R ∧
      ∀ u : AngleSlot s.M → ℝ, Propagation.Box u →
        Tendsto (markProbe s (d.ref.δ i) u) (𝓝[≠] 0) (𝓝 (Degrees.ray u R 1).im) := by
  fin_cases i
  · exact generated_small (s:=s.other (d.ref.small 0) (d.ref.fixed 1)) q.left 0
  exact generated_small (s:=s.other (d.ref.fixed 0) (d.ref.small 1)) q.right 1

include old ht e shared b in
theorem main_probe :
    ∃ F : Series (AngleSlot s.M), ChargedMean s i d.leaf 2 F ∧
      ∀ u : AngleSlot s.M → ℝ, Propagation.Box u →
        Tendsto (markProbe s (d.ref.g i) u) (𝓝[≠] 0)
          (𝓝 (α * mixedIntegral T u f g + (Degrees.ray u F 1).im)) := by
  let s' := s.other (d.ref.fixed 0) (d.ref.fixed 1)
  have r₀ : ∀ i U V, (s'.φ i U).im = (s'.φ i V).im := by
    intro i
    fin_cases i
    · exact d.ref.real 0
    exact d.ref.real 1
  fin_cases i
  · exact generated_reference (s:=s') q.realPair old ht T e shared.pair 0 b r₀
  exact generated_reference (s:=s') q.realPair old ht T e shared.pair 1 b r₀

lemma probe_split (t : ℝ) :
    markProbe s (s.φ i) u t = markProbe s (d.ref.g i) u t + markProbe s (d.ref.δ i) u t := by
  have y (V) : meanChange s (s.φ i) V =
      meanChange s (d.ref.g i) V + meanChange s (d.ref.δ i) V := by
    unfold meanChange
    rw [← d.ref.add i,s.conditional_add V (g:=d.ref.δ i) ((d.ref.fixed i).valid.1)
      ((d.ref.small i).valid.1)]
    ring
  simp only [markProbe,Probe.second,y,← Complex.add_im]
  congr 1
  ring

#print axioms small_probe
#print axioms main_probe
#print axioms probe_split
end Retained
end Carry
end YMCS.Marked.XJ.Match.Compatible
end

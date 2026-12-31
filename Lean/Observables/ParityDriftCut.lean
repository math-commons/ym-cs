import ParityDriftVariance
import ParityMixedUpdate
/-!
# The generated imaginary mark in low angular coordinates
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
open ScoreRows.Propagation Retained
namespace Passage
variable (v : Passage r X z ρ) (T : v.Core) (ht : 0 < τ)
    (u : AngleSlot v.w.M → ℝ)
    {f g : v.first.Tangent → ℝ}
open Phase YMCS.Curvature.Jet.Response
variable (a : Reference v.first) (m : v.first.Response)
    (b : Paired a m α) (y : RealBond v.first)
    (q : (v.w.splitTests v.d a y).Terms) (shared : q.Shared)
    (F : Account v.first) (tracks : Phase.Tracks F v.w.J m) (e : m.Quadratic) (i : Fin 2)
open YMCS.Degrees YMCS.SeriesGradient
open PairStep.Inherited.Resolution


def insertionMark (i : Fin 2) := if i = 0 then m.X else m.Y

def incrementFor (i : Fin 2) (f : v.first.Tangent → ℝ) (A : v.last.Tangent) :=
  let K := (v.edgeOf ht (v.form T)).K
  K.pair f (v.insertionMark m i) A - K.pair f (v.insertionMark m i) 0

include e in
lemma insertion_quad : QuadPoly (v.insertionMark m i) := by
  fin_cases i
  · exact ⟨m.x,e.x⟩
  exact ⟨m.y,e.y⟩

include b in
lemma insertion_lead : ReferenceLead (a.φ i) (v.insertionMark m i) α := by
  fin_cases i
  · exact b.left
  exact b.right

set_option maxHeartbeats 1200000 in
include b shared tracks e in
theorem mark_expansion :
    let s := v.w.step v.d
    ∃ D R : Series (AngleSlot v.w.M),
      ChargedMean s i (r.leaf z v.w.β) 2 D ∧ ChargedMean s i (r.oddLeaf z v.w.β) 1 R ∧
      ∀ u : AngleSlot v.w.M → ℝ, Propagation.Box u →
        Tendsto (fun t => (Probe.second (fun t : ℝ => v.generated (some i)
          (expPoint p.t (t • u))) t).im) (𝓝[≠] 0)
          (𝓝 (α * (Ball.factor v.radius * v.incrementFor T ht m i (F.actual m)
              (coarse s u)) + (Degrees.ray u D 1).im + (Degrees.ray u R 1).im)) := by
  obtain ⟨C,k⟩ := v.w.edge.solved
  let s := v.w.step v.d
  let d := v.w.splitTests v.d a y
  have t₀ := measures F tracks (has_gate s.move).pos (r.threshold_floor.trans v.w.start)
  obtain ⟨D,u₀,j⟩ := main_probe (s:=s) (d:=d) (C:=C) k ht T t₀ i q shared
    (v.insertion_lead a m b i)
  obtain ⟨R,w,l⟩ := small_probe (s:=s) (d:=d) i q
  refine ⟨D,R,u₀,w,?_⟩
  intro u hu
  have e₀ := v.mixed_cutoff T ht u (v.actual_quad m F e) (v.insertion_quad m e i)
  dsimp only at e₀
  have c := (j u hu).add (l u hu)
  rw [e₀] at c
  apply c.congr
  intro t
  exact (probe_split (s:=s) (d:=d) u i t).symm

#print axioms insertion_quad
#print axioms insertion_lead
#print axioms mark_expansion
end Passage
end Carry
end YMCS.Marked.XJ.Match.Compatible
end

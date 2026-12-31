import ParityFieldBond
/-!
# Express the remaining differences in terms of incoming errors and displacements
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


open YMCS.Curvature
variable (hu : Propagation.Box u)
attribute [local instance] cutMeasure cutBorel
open YMCS.Conditioned

variable {h : v.first.Tangent → ℝ}

open ScoreRows.Propagation.Assembly.Smoothing.MatrixData
open Retained
variable {γ D K : ℝ} (s₀ : Phase.Spatial p γ D) (a₀ : 0 ≤ K) (c₀ : BoundedLift l τ K)
variable (wide : 2 * radialCost p ≤ v.w.F)
local notation "LiftR" => YMCS.Curvature.Block.Route.highMap (v.form T)
local notation "LiftL" => YMCS.Curvature.Block.Route.lowMap v.w.D
local notation "Low" => localLow (v.w.step v.d) u
local notation "Chart" => coarse (v.w.step v.d) u


def pairAt (f g : v.first.Tangent → ℝ) :=
  let R := (v.edgeOf ht (v.form T)).K
  R.pair f g Chart - R.pair f g 0

lemma pair_at (a : QuadPoly f) (b : QuadPoly g) :
    v.pairAt T ht u f g = crossTerm g Low (v.pushHigh T f a u) :=
  projected_pair LiftR LiftL a b Chart

def realGap (α : ℝ) :=
  v.pairAt T ht u (F.actual m) (realJet y.ψ) - α^2 * v.pairAt T ht u m.H m.XY

include e in
theorem real_read (α : ℝ) :
    v.realGap T ht u m y F α =
      crossTerm (pairGap y m α) Low (v.pushHigh T (F.actual m) (v.actual_quad m F e) u) +
      α^2 * crossTerm m.XY Low (v.pushHigh T F.jetSum (v.correction_quad F) u) := by
  have w : QuadPoly m.XY := ⟨m.xy,e.xy⟩
  have d := exchange_change LiftR (h:=m.H) (j:=F.actual m) (d:=F.jetSum)
    (fun _ => rfl) ⟨m.h,e.h⟩ (v.actual_quad m F e) (v.correction_quad F) w Low Low
  rw [cross_symm m.XY _ Low,cross_symm m.XY (Matching.kick LiftR ⟨m.h,e.h⟩ Low) Low] at d
  rw [realGap,v.pair_at T ht u (v.actual_quad m F e) (v.signed_bond y).1,
    v.pair_at T ht u ⟨m.h,e.h⟩ w]
  change crossTerm m.XY Low (v.pushHigh T _ (v.actual_quad m F e) u) -
    crossTerm m.XY Low (v.pushHigh T _ ⟨m.h,e.h⟩ u) =
      crossTerm m.XY Low (v.pushHigh T _ (v.correction_quad F) u) at d
  rw [← d]
  unfold crossTerm pairGap realJet
  ring

def crossedGap (α : ℝ) (i j : Fin 2) :=
  α * (v.pairAt T ht u (v.insertionMark m i) (v.retainedMark (some j)) -
    α * v.pairAt T ht u (v.insertionMark m i) (m.mixedField (some j)))

include e in
theorem odd_read (α : ℝ) (j : Fin 2) :
    v.crossedGap T ht u m α i j = crossTerm (mixedGap (D:=v.first) m α (some j))
      Low (α • v.pushHigh T _ (v.insertion_quad m e i) u) := by
  have d := v.mixed_poly m e α (some j)
  have k : QuadPoly (m.mixedField (some j)) := by
    fin_cases j
    · exact ⟨m.hx,e.hx⟩
    exact ⟨m.hy,e.hy⟩
  erw [crossedGap,v.pair_at T ht u (v.insertion_quad m e i) (v.retained_quad j),
    v.pair_at T ht u (v.insertion_quad m e i) k,← cross_linear d.1 d.2,
    map_smul,smul_eq_mul,cross_linear]
  unfold crossTerm mixedGap retainedMark mixedScale
  ring

#print axioms pair_at
#print axioms real_read
#print axioms odd_read
end Passage
end Carry
end YMCS.Marked.XJ.Match.Compatible
end

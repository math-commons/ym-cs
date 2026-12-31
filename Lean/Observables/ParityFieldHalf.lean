import ParityFieldBalance
/-!
# The additional term is a Gaussian covariance difference on all retained fields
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


def atPair (f g : v.first.Tangent → ℝ) (A : v.last.Tangent) :=
  let R := (v.edgeOf ht (v.form T)).K
  R.pair f g A - R.pair f g 0

lemma at_pair_quad (x : QuadPoly f) (y : QuadPoly g) : QuadPoly (v.atPair T ht f g) :=
  (show QuadPoly ((v.edgeOf ht (v.form T)).K.pair f g) from
    ⟨Stage.poly_pair _ x.1 y.1,quadratic_cov LiftL LiftR x.1 x.2 y.1 y.2⟩).sub
      ⟨.const _,by intro _ _; ring⟩

variable (P₀ : Fin 2 → v.first.Tangent → ℝ)

def oldPair (α : ℝ) (A : v.last.Tangent) :=
  α * (v.atPair T ht m.X (P₀ 1) A + v.atPair T ht m.Y (P₀ 0) A)

include e in
theorem old_quad (d : ∀ i, QuadPoly (P₀ i)) (α : ℝ) :
    QuadPoly (v.oldPair T ht m P₀ α) := by
  have x := v.at_pair_quad T ht ⟨m.x,e.x⟩ (d 1)
  have y := v.at_pair_quad T ht ⟨m.y,e.y⟩ (d 0)
  exact (show QuadPoly (fun A =>
    v.atPair T ht m.X (P₀ 1) A + v.atPair T ht m.Y (P₀ 0) A) from
      ⟨x.1.add y.1,x.2.add y.2⟩).scale _

include e in
lemma refold_eq (α : ℝ) (d : QuadPoly f) :
    v.refold T u m e i α f = α * v.atPair T ht (v.insertionMark m i) f Chart := by
  erw [refold,← cross_linear d.1 d.2,map_smul,smul_eq_mul,cross_linear]
  exact congrArg (α * ·) (v.pair_at T ht u (v.insertion_quad m e i) d).symm

include e in
theorem old_pair_eq (d : ∀ i, QuadPoly (P₀ i)) (α : ℝ) :
    v.oldPair T ht m P₀ α Chart = v.oldPart T u m e α P₀ := by
  rw [oldPair,mul_add,oldPart,v.refold_eq T ht u m e 0 α (d 1),v.refold_eq T ht u m e 1 α (d 0)]
  rfl

#print axioms old_quad
#print axioms old_pair_eq
end Passage
end Carry
end YMCS.Marked.XJ.Match.Compatible
end

import ParityDriftJet
/-!
# The phase–mark expansion on arbitrary coarse fields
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

local instance driftMeasure {M : Shape} : MeasurableSpace (Space2 l M) := borel _
local instance driftBorel {M : Shape} : BorelSpace (Space2 l M) := ⟨rfl⟩

include e in
lemma increment_scale (c : QuadPoly f) (A : v.last.Tangent) (t : ℝ) :
    v.incrementFor T ht m i f (t • A) = t^2 * v.incrementFor T ht m i f A := by
  let K := (v.edgeOf ht (v.form T)).K
  have d := v.insertion_quad m e i
  have k : QuadraticPart (K.pair f (v.insertionMark m i)) :=
    quadratic_cov (YMCS.Curvature.Block.Route.lowMap v.w.D)
      (YMCS.Curvature.Block.Route.highMap (v.form T)) c.1 c.2 d.1 d.2
  exact k.scale (K.poly_pair c.1 d.1) A t

def angularError (D : Series (AngleSlot v.w.M)) (A : v.last.Tangent) :=
  (evaluateReal D (Retained.direction p.t A)).im

lemma angular_scale (D : Series (AngleSlot v.w.M)) (h : degreePart 2 D = D)
    (A : v.last.Tangent) (t : ℝ) :
    v.angularError D (t • A) = t^2 * v.angularError D A := by
  have d : Retained.direction p.t (t • A) = t • Retained.direction p.t A := by
    funext i
    simp [Retained.direction,asSpace]
    ring
  have j := at_degree D (Retained.direction p.t A) 2 t
  rw [h] at j
  erw [angularError,angularError,d,j,← Complex.ofReal_pow,Complex.mul_im,
    Complex.ofReal_im,Complex.ofReal_re,zero_mul,add_zero]

lemma direction_coarse (s : PairStep 1) (u : AngleSlot s.M → ℝ) :
    Retained.direction s.p.t (coarse s u) = u := by
  have h := (has_gate s.move).pos
  funext i
  change (s.p.t/2)⁻¹ * (s.p.t/2 * u i) = u i
  rw [inv_mul_cancel_left₀ (by positivity)]

set_option maxHeartbeats 1500000 in
include b shared tracks e in
theorem mark_global :
    let s := v.w.step v.d
    ∃ D R : Series (AngleSlot v.w.M),
      ChargedMean s i (r.leaf z v.w.β) 2 D ∧ ChargedMean s i (r.oddLeaf z v.w.β) 1 R ∧
      ∀ A : v.last.Tangent, (Retained.jet (v.generated (some i)) A).im =
        α * (Ball.factor v.radius * v.incrementFor T ht m i (F.actual m) A) +
          v.angularError D A + v.angularError R A := by
  let s := v.w.step v.d
  obtain ⟨D,R,d,w,k⟩ := v.mark_expansion T ht a m b y q shared F tracks e i
  refine ⟨D,R,d,w,fun A => ?_⟩
  obtain ⟨u,c,g⟩ := normalize_box (Retained.direction p.t A)
  let t := ‖Retained.direction p.t A‖
  have r₀ : t • coarse s u = A := by
    erw [← coarse_smul,show t • u = Retained.direction s.p.t A from g,coarse_direction]
  have j := k u c
  have q₀ := (Complex.continuous_im.tendsto _).comp (v.generated_limit ht i (coarse s u))
  have key : (Retained.jet (v.generated (some i)) (coarse s u)).im =
      α * (Ball.factor v.radius * v.incrementFor T ht m i (F.actual m) (coarse s u)) +
        v.angularError D (coarse s u) + v.angularError R (coarse s u) := by
    have k₀ : Retained.direction p.t (coarse s u) = u := direction_coarse s u
    erw [angularError,angularError,k₀]
    simp only [ray_unrestricted,one_smul] at j
    apply tendsto_nhds_unique q₀
    refine j.congr ?_
    intro x
    exact congrArg (fun w : ℝ → Field s.M =>
      (Probe.second (fun t => v.generated (some i) (w t)) x).im)
      (funext (coarse_path s u)).symm
  erw [← r₀,v.generated_scale ht i (coarse s u) t,← Complex.ofReal_pow]
  erw [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,key,
    v.angular_scale D d.1 (coarse s u) t,v.angular_scale R w.1 (coarse s u) t,
    v.increment_scale T ht m e i (v.actual_quad m F e) (coarse s u) t]
  ring

#print axioms increment_scale
#print axioms angular_scale
#print axioms mark_global
end Passage
end Carry
end YMCS.Marked.XJ.Match.Compatible
end

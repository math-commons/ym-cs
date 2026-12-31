import ParityReferenceGerm
import ParityJointReading
import ParityQuadraticMean
/-!
# Identification of a reference probe with a centered Gaussian mean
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

structure ReferenceLead (f : Field N → ℂ) (q : Fields N → ℝ) (α : ℝ) : Prop where
  quadratic : QuadraticPart q
  read : ∀ {V : ℝ → Field N} {A : Fields N}, atIdentity V (vel (asSpace A)) →
    Tendsto (Probe.second (fun s => f (V s))) (𝓝[≠] 0)
      (𝓝 ((α * (q A - q 0):ℝ):ℂ))

theorem ReferenceLead.high (s : PairStep 1)
    (a : Field (Cells.fine s.l s.M) → ℂ) (m : Fields (Cells.fine s.l s.M) → ℝ)
    (d : ReferenceLead a m α) (T : CoreForm s.E s.p.t 0) (Y : Modes s.l s.M) :
    Flow.evenPart s T a Y = α * (m (highField T Y) - m 0) := by
  have e : s.explore T a Y = fun t => a (Wilson.path (highField T Y) t) := by
    funext t
    rw [PairStep.explore,high_path]
  have b := (d.read (Clover.path_tangent (highField T Y))).mono_left (nhdsGT_le_nhdsNE 0)
  rw [Flow.evenPart,Flow.coefficient,e,b.limUnder_eq,Complex.ofReal_re]

lemma probe_germ {a b : ℝ → ℂ} (h : a =ᶠ[𝓝 0] b) :
    Probe.second a =ᶠ[𝓝[≠] 0] Probe.second b := by
  have n : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg : Continuous (fun t : ℝ => -t)).tendsto 0
  filter_upwards [h.filter_mono nhdsWithin_le_nhds,
    (h.comp_tendsto n).filter_mono nhdsWithin_le_nhds] with t x y
  change a (-t) = b (-t) at y
  rw [Probe.second,Probe.second,x,y,h.self_of_nhds]

namespace Passage
variable (v : Passage r X z ρ) (a : Reference v.first) (j : Fin 2)
    (T : v.Core) (ht : 0 < τ)

local instance modeMeasure {M : Shape} : MeasurableSpace (Space2 l M) := borel _
local instance modeBorel {M : Shape} : BorelSpace (Space2 l M) := ⟨rfl⟩

set_option maxHeartbeats 900000 in
theorem push_lead {m : v.first.Tangent → ℝ} (poly : YMCS.Curvature.Block.Matching.Poly m)
    (b : ReferenceLead (a.φ j) m α) :
    ReferenceLead (v.w.reference v.d a j) ((v.edgeOf ht (v.form T)).K.mean m) α := by
  refine ⟨quadratic_next (YMCS.Curvature.Block.Route.lowMap v.w.D) (YMCS.Curvature.Block.Route.highMap (v.form T)) poly b.quadratic,?_⟩
  intro V A k
  have u := b.read (v.accepted_move ht k)
  have e : (fun s => v.w.reference v.d a j (V s)) =ᶠ[𝓝 0]
      fun s => a.φ j (v.w.E.center (V s)) :=
    (identity_limit k).eventually (v.near_reference a j)
  have q := quadratic_mean (YMCS.Curvature.Block.Route.lowMap v.w.D) (YMCS.Curvature.Block.Route.highMap (v.form T)) poly b.quadratic A
  change _ = m (lowLift v.w.D A) - m 0 at q
  rw [← q] at u
  exact u.congr' (probe_germ e).symm
end Passage

#print axioms ReferenceLead.high
#print axioms Passage.push_lead
end Carry
end YMCS.Marked.XJ.Match.Compatible
end

import ParityGaugeJet
import ParityCrossActual
import ParityCrossScale
/-!
# Conversion of the retained angular chart to arbitrary field velocities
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
open YMCS.Degrees YMCS.SeriesGradient

lemma coarse_smul (s : PairStep 1) (u : AngleSlot s.M → ℝ) (r : ℝ) :
    coarse s (r • u) = r • coarse s u := by
  funext j y i
  change s.p.t/2 * (r * u ((y,i),j)) = r * (s.p.t/2 * u ((y,i),j))
  ring

lemma coarse_direction (s : PairStep 1) (A : Fields s.M) :
    coarse s (Retained.direction s.p.t A) = A := by
  have h := (has_gate s.move).pos
  funext j y i
  change s.p.t/2 * ((s.p.t/2)⁻¹ * A j y i) = A j y i
  rw [mul_inv_cancel_left₀ (by positivity)]

lemma coarse_path (s : PairStep 1) (u : AngleSlot s.M → ℝ) (r : ℝ) :
    Wilson.path (coarse s u) r = expPoint s.p.t (r • u) := by
  funext e
  change Angular.put (asSpace (r • coarse s u) e) =
    Angular.put (asSpace (coarse s (r • u)) e)
  rw [coarse_smul]

lemma extend_coarse (s : PairStep 1) (f : Field s.M → ℂ) (B : Fields s.M → ℝ)
    (F : Series (AngleSlot s.M)) (q : degreePart 2 F = F)
    (k : ∀ A (r : ℝ), Retained.jet f (r • A) = (r:ℂ)^2 * Retained.jet f A)
    (b : ∀ A (r : ℝ), B (r • A) = r^2 * B A)
    (e : ∀ u : AngleSlot s.M → ℝ, (∀ i, |u i| ≤ 1) →
      Tendsto (Probe.second (fun t : ℝ => f (expPoint s.p.t (t • u)))) (𝓝[≠] 0)
        (𝓝 ((B (coarse s u):ℂ) + Degrees.ray u F 1))) (A : Fields s.M) :
    Retained.jet f A = (B A:ℂ) + evaluateReal F (Retained.direction s.p.t A) := by
  obtain ⟨u,c,d⟩ := normalize_box (Retained.direction s.p.t A)
  let R := ‖Retained.direction s.p.t A‖
  have a : R • coarse s u = A := by
    rw [← coarse_smul,show R • u = Retained.direction s.p.t A from d,coarse_direction]
  have i : Retained.jet f (coarse s u) = (B (coarse s u):ℂ) + evaluateReal F u := by
    have j := (e u c).limUnder_eq
    simp only [← coarse_path,ray_unrestricted,one_smul] at j
    exact j
  have j := at_degree F u 2 R
  rw [q,show R • u = Retained.direction s.p.t A from d] at j
  rw [j,← a,k,i,b,Complex.ofReal_mul,Complex.ofReal_pow,mul_add]

#print axioms coarse_path
#print axioms extend_coarse
end Passage
end Carry
end YMCS.Marked.XJ.Match.Compatible
end

import ParityComplexWilson
import JetBilinear
/-!
# An imaginary mixed covariance with one real reference insertion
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


lemma mark_integrable_at_zero {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : ℝ → Ω → ℂ} {x : Ω → ℂ} (c : MarkLimit μ f x) :
    Integrable x μ := by
  obtain ⟨C,b⟩ := c.bounded
  have y : Integrable (f 0) μ :=
    (integrable_const C).mono' c.measurable.self_of_nhds b.self_of_nhds
  apply y.congr
  filter_upwards [c.converges] with ω p
  by_contra g
  exact (p.eventually (eventually_ne_nhds (Ne.symm g))).self_of_nhds rfl

theorem ref_slope {F : s.InputField} (x : ReferenceLead F f α) :
    complexSlope T u F = fun Y => ((α * crossed T u f Y:ℝ):ℂ) := by
  have j (B) : jet F B = ((α * (f B - f 0):ℝ):ℂ) := (x.read (Clover.path_tangent B)).limUnder_eq
  funext Y
  simp only [complexSlope,j,crossed,crossTerm]
  push_cast
  ring

def oddJet (F : Field N → ℂ) (A : Fields N) := (jet F A).im

theorem small_slope {F : s.InputField} (Y : Modes s.l s.M) :
    (complexSlope T u F Y).im = crossed T u (oddJet F) Y := by
  simp only [complexSlope,Complex.sub_im,crossed,crossTerm,oddJet]

include old ht d v in
theorem mixed_read (i j : Fin 2) {b w : ℝ}
    (h₀ : s.TestField i (s.φ i) b) (h₁ : s.TestField j (s.φ j) w)
    (x : ReferenceLead (s.φ i) f α) :
    (complexPair T u (s.φ i) (s.φ j)).im =
      α * Response.cov (cutLaw s) (crossed T u f) (crossed T u (oddJet (s.φ j))) := by
  letI := cut_prob s
  have d₀ : disk (atLow u) := by intro j; simpa [atLow] using d j
  have a := complex_limit v old ht T u i d₀ h₀
  have b₁ := complex_limit v old ht T u j d₀ h₁
  have z (Y) : (complexSlope T u (s.φ i) Y).im = 0 := by
    rw [ref_slope T u x,Complex.ofReal_im]
  rw [complexPair,Response.real_mark (mark_integrable_at_zero a) (mark_integrable_at_zero b₁)
    (mark_integrable_at_zero (a.product b₁)) z]
  simp only [ref_slope T u x,Complex.ofReal_re,small_slope,Response.cov,mul_assoc,
    integral_const_mul,mul_sub]

#print axioms ref_slope
#print axioms small_slope
#print axioms mixed_read
end Retained
end Carry
end YMCS.Marked.XJ.Match.Compatible
end

import WSignalAmount
import WSignalGuarantee
/-!
# Uniform mean lower bound on the actual placement law for an accepted plan
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Metric
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball.Slot
open YMCS.Triple YMCS.Torus.Vacuum
open Cells Slice Slice.Continuation Comparison Prediction
open YMCS.MeanSeries YMCS.Ward.Path
open ScoreRows.Propagation ScoreRows.Propagation.Assembly.Moving
open YMCS.AbsoluteComposition YMCS.Occurrence YMCS.AbsoluteSeries
open YMCS.SpatialCost YMCS.Evaluation YMCS.RowSubstitution
open Stable
open scoped Matrix.Norms.L2Operator
open Matrix NormedSpace

open ScoreRows.Propagation.Assembly
open YMCS.Marked.XJ.Match.Compatible.LocalLift (SingleChart)
open LatticePaths
variable {l : ℕ+} {M N : Shape} {β₀ β τ t b ε δ ξ Z μ₁ H₁ : ℝ}
    {m H R K : ℝ} {s₀ s : Scale l m H}
    {σ : ℝ} {hσ : 0 ≤ σ} {k : ℤ}
    {A : Field (fine l M) → ℝ} {B : Branch l M β τ A}
    {i : ℕ} {G : Dens (fine l M)} {E : Branch l M β τ (candidate i t β A G)}
    {J : Field M → ℂ} {U : (Field N → ℂ) → Field M → ℂ}
    {w₁ B₀ : ℝ}
    {n : ℕ} (C : Panel.Family N n)
    (π₁ : Plan s₀ s R K t b τ δ ξ Z μ₁ H₁ hσ N β₀ k i M β J U)


namespace Signal
open YMCS.Curvature.Block
open scoped RealInnerProductSpace

open YMCS.Torus.Bridge YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
open YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
variable {θ ρ α z : ℝ} {a p L : ℕ} {f : Bump}

theorem mean (d : 9 * Fintype.card (Site M) < p)
    (v : 0 < δ) (u : 0 < β₀) (ht : 0 < τ) (hb : 0 ≤ b) (o : Supply π₁)
    (shape : ∀ j, (N j).val = L)
    (hθ : 0 < θ) (small : θ < 1/2) (g : 1 ≤ θ^2*L)
    (w : 0 < α) (P : 0 < z) (e : θ = Real.exp (-ρ/(α*z)))
    (s : Real.sqrt θ ≤ α/2) (t : 4*α*z ≤ ρ)
    (side : α*L/2 ≤ a) (h : 4*a < L) (room : 3*a*p < L)
    (βlim : β₀ ≤ L/z) (m : 0 < f.total N) (box : Support θ f) :
    ∃ y : Site N, ρ/(4096*p^2) ≤ avg2 (sampleLaw f N θ)
      (fun i j => gramAt π₁ (y+ground i) (y+ground j) 0 1 a) := by
  have hL : 0 < L := by omega
  let L' : ℕ+ := ⟨L,hL⟩
  have eq : N = Torus.cube L' := funext (fun j => Subtype.ext (shape j))
  subst N
  have hp : 0 < p := by omega
  have ha : 0 < a := by exact_mod_cast (show 0 < (a:ℝ) from lt_of_lt_of_le (by positivity) side)
  have V := length_fit hθ small g w P e s t side
  have hJ := stack_pos w P t
  obtain ⟨y,z⟩ := guarantee π₁ d v u ht hb o ha hJ h
    (show 0 < Momentum.length L θ by unfold Momentum.length; omega) V room
    (fun i : Placement (Torus.cube L') θ => ground i) (sampleLaw f _ θ)
    (probability m) (fun j x => support_sample box shape j x)
  exact ⟨y,(stack_price w P t side u βlim hp).trans z⟩

#print axioms mean
end Signal
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

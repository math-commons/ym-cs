import LevelTiltSigned
/-!
# Disk and moment data solely on the physical output cap
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.PureGuard
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.Level.Noise
variable {l : ℕ+} {M : Shape} {τ β r q a u s p α K t δ w : ℝ}
  {W : Comparison.Window l M} {A : Field (fine l M) → ℝ}
  {V : Field M} {U : Field (fine l M)}
  {Z : Form (Slice.bare l M τ A V U)}
open Slice.Continuation.Combined.Axial Smoothing.MatrixData
variable {h b ε η : ℝ} {n d : ℕ}
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.WilsonLoop.Time.Step YMCS.Marked.FiniteLevel.Depth
open YMCS.Contour YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Positive
open scoped ENNReal
variable {I : Laws (fine l M)} {ht : 0 ≤ t} {v η₀ : ℝ}
variable {R θ price : ℝ} {φ : Field M → Field (fine l M) → ℝ}
open Metric

structure TiltData (l : ℕ+) (M : Shape) where
  φ : Field M → Field (fine l M) → ℝ
  A : Field M → ℝ
  F : Field M → ℂ → ℂ
  a : Field M → ℝ
  c : Field M → ℝ
  θ : ℝ
  V : ℝ
  R : ℝ

namespace TiltData
variable (f : TiltData l M)

structure Disk (W : Comparison.Window l M) (I : Laws (fine l M)) (s t price : ℝ) : Prop where
  nn : 0 ≤ f.θ
  small : f.θ ≤ 1
  disk : 1 < f.R
  liftPhase : ∀ V ∈ Noise.region M s, LiftedAt W t I V (f.φ V)
  diff : ∀ V ∈ Noise.region M s, DifferentiableOn ℂ (f.F V) (ball 0 f.R)
  val : ∀ V ∈ Noise.region M s, ∀ z ∈ ball (0:ℂ) f.R,
    Contour.tilt (prior (fine l M)) (weight W t I V) (f.φ V) z =
      Complex.exp (f.a V + z * f.c V + f.F V z)
  size : ∀ V ∈ Noise.region M s, ∃ B : ℝ, 2*B*(1/f.R)^2 ≤ f.θ*f.A V ∧
    ∀ z ∈ ball (0:ℂ) f.R, ‖f.F V z‖ ≤ B
  paid : f.θ*f.V ≤ price

def Moment (W : Comparison.Window l M) (I : Laws (fine l M)) (s t : ℝ) :=
  IntegrableOn (fun V => outgoing W t I V * Real.exp (f.A V)) (Noise.region M s) (prior M) ∧
  (∫ V in Noise.region M s, outgoing W t I V * Real.exp (f.A V) ∂prior M) ≤
    Real.exp f.V * ∫ V in Noise.region M s, outgoing W t I V ∂prior M

def fiber (W : Comparison.Window l M) (I : Laws (fine l M)) (s t : ℝ) : Contour.Fiber where
  X := Field M
  Y := Field (fine l M)
  μ := (prior M).restrict (Noise.region M s)
  ν := prior (fine l M)
  w := fun V => if V ∈ Noise.region M s then weight W t I V else fun _ => 1
  φ := fun V => if V ∈ Noise.region M s then f.φ V else fun _ => 0
  A := fun V => if V ∈ Noise.region M s then f.A V else 0
  θ := f.θ
  V := f.V
  R := f.R
  F := fun V => if V ∈ Noise.region M s then f.F V else fun _ => 0
  a := fun V => if V ∈ Noise.region M s then f.a V else 0
  c := fun V => if V ∈ Noise.region M s then f.c V else 0

lemma same_in (W : Comparison.Window l M) (I : Laws (fine l M)) (s t : ℝ) :
    (fiber f W I s t).W =ᵐ[(prior M).restrict (Noise.region M s)] incoming W t I := by
  filter_upwards [ae_restrict_mem (borel M s)] with V hV
  simp only [Contour.Fiber.W, fiber, if_pos hV, incoming]
  rfl

end TiltData
#print axioms TiltData.same_in

end YMCS.Level.PureGuard

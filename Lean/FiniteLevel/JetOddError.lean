import JetTangent
import JetDeleteMean
/-!
# A one-step bound on the nonlinear part of the odd signal

Only quadratic marked jets and a single insertion of the imaginary
bulk coefficient remain. The bound preserves the separation of the
two marks in the direct contribution.
-/
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Jet
open Vertices CountableRows Occurrence Marked.Rows TagMoment TagStep
open Torus Torus.Vacuum Torus.Vacuum.Slice
open LocalRoot RootError
variable {ι α : Type} [LinearOrder ι] [Fintype ι] [Countable α]
    (V : Input ι α Colour.Triple ℂ) (P : Parameters)
    (s : Spare P) (row : Row V (twice P s))

open Response

def loadFactor (t δ : ℝ) (N : ℕ) := (coefficient N / δ * t)^N

section
variable (j : Fin 1 ↪ ι) (tag : α → Option (Fin 1)) {v w : α → ℂ}
  (hit : Support V j tag) {η : ℝ}

def oddMean (v w : α → ℂ) :=
  (∫ X, oddMark V P s tag v 0 X ∂gaussian ι P) +
    cov (gaussian ι P) (phase V P tag w s) (lead V P tag w s 0)

include row hit in
theorem mean_odd_error (h : Change v w (fun _ => 0) 0 η)
    (q : Quiet V tag v) (r : RealPart V P tag w s) :
    |(base V P tag v s 0 + meanResponse V P tag v s 0).im - oddMean V P s tag v w| ≤
      η * loadFactor P.t P.δ 4 := by
  obtain ⟨hv,hw⟩ := RootError.disk h le_rfl (fun _ => le_rfl)
  have u := (Complex.abs_im_le_norm _).trans
    (delete_mean V P s row j tag hit h q (quiet_projection V tag h q) 0)
  rw [Complex.sub_im,r.inherited row hw (quiet_projection V tag h q)] at u
  rw [Complex.add_im,oddMean,base,im_avg (quad_int V P tag v s row hv q 0)]
  unfold oddMark
  rw [add_sub_add_left_eq_sub]
  exact u
end

variable (j : Fin 2 ↪ ι) (tag : α → Option (Fin 2)) {v w : α → ℂ}
  (hit : Support V j tag)
variable {Y : Type} [DecidableEq Y] [PseudoMetricSpace Y]
  {p : ι → Y} {L : α → Finset Y} {D : α → ℝ} {ρ η : ℝ}
  (nn : ∀ a, 0 ≤ D a) (inc : ∀ a, ∀ x ∈ V.S a, p x ∈ L a)
  (diam : ∀ a, ∀ y ∈ L a, ∀ z ∈ L a, dist y z ≤ D a)
  (h : Change v w D ρ η) (hr : 0 ≤ ρ)


def oddPair (v w : α → ℂ) :=
  tangent V P s tag v w 0 1 +
  third (gaussian ι P) (phase V P tag w s) (lead V P tag w s 0) (lead V P tag w s 1)

def pairLoad (t δ η : ℝ) := η * loadFactor t δ 6 + η^2 * loadFactor t δ 4

include row hit nn inc diam h hr
theorem pair_odd_error (q : Quiet V tag v) (r : RealPart V P tag w s) :
    |(covariance (gaussian ι P) (quadField V P tag v s 0) (quadField V P tag v s 1) +
      pairResponse V P tag v s 0 1).im - oddPair V P s tag v w| ≤
    Real.exp (-(ρ*dist (p (j 1)) (p (j 0)))) * pairLoad P.t P.δ η := by
  have hw := (RootError.disk h hr nn).2
  have qw := quiet_projection V tag h q
  have u := (Complex.abs_im_le_norm _).trans (delete_pair V P s row j tag hit nn inc diam h hr q qw)
  rw [Complex.sub_im,r.direct row hw qw] at u
  have d := mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans
    (variation_bound V P s row j tag hit nn inc diam h hr q)) (sq_nonneg η)
  rw [← abs_of_nonneg (sq_nonneg η)] at d
  rw [← abs_mul,abs_of_nonneg (sq_nonneg η)] at d
  rw [Complex.add_im,linearize V P s row tag h nn hr q r,oddPair,add_assoc,add_sub_add_left_eq_sub,
    add_sub_assoc]
  exact (abs_add_le _ _).trans ((add_le_add d u).trans_eq (by unfold pairLoad loadFactor; ring))

#print axioms mean_odd_error
#print axioms pair_odd_error
end YMCS.Curvature.Jet
end

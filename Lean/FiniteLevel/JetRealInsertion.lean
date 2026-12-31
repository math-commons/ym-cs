import JetOddResponse
/-!
# Response of real marks to a general complex bulk input

Keep both sources of phase. The imaginary part of the grade-one
term can couple to a cubic insertion. It also enters the imaginary
part of the second density coefficient via its real partner.
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology Classical YMCS.AbsoluteSeries
namespace YMCS.Curvature.Jet.Response
open Vertices CountableRows Occurrence Marked.Rows TagMoment TagStep
open AbsoluteSeries Evaluation Torus Torus.Vacuum
open Torus.WilsonLoop.Marked.High (Taylor sample has_mode sample_product sample_atom)
variable {ι α : Type} [LinearOrder ι] [Fintype ι] [Countable α]
    (V : Input ι α Colour.Triple ℂ) (P : Parameters)
    {n : ℕ} (tag : α → Option (Fin n)) (v : α → ℂ)
variable (s : Spare P) (row : Row V (twice P s))
    (hv : ∀ a, ‖v a‖ ≤ 1) (j : Fin n ↪ ι) (hit : Support V j tag)

def drift (X : ι → Colour.Triple) := (U V P tag v s 1 X).im
def curvature (X : ι → Colour.Triple) :=
  phase V P tag v s X + (U V P tag v s 1 X).re * drift V P tag v s X
def cubic (i : Fin n) (X : ι → Colour.Triple) := (Y V P tag v s i 3 X).re

section
variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (A B : Ω → ℝ)

/-- Linear in the two density coefficients. Both normalizations are explicit. -/
def oddMean (f p : Ω → ℝ) :=
  (∫ X, B X * p X + A X * f X ∂μ) - (∫ X, A X ∂μ) * (∫ X, f X ∂μ)

def oddPair (f p g q : Ω → ℝ) :=
  oddMean μ A B (fun X => f X * g X) (fun X => f X * q X + p X * g X) -
    (∫ X, f X ∂μ) * oddMean μ A B g q - oddMean μ A B f p * (∫ X, g X ∂μ)

theorem zero_drift (f p g q : Ω → ℝ) :
    oddPair μ A (fun _ => 0) f p g q = third μ A f g := by
  simp [oddPair,oddMean,third,cov]
end

omit [LinearOrder ι] [Countable α] [Fintype ι] in
lemma curvature_eq (X : ι → Colour.Triple) :
    (termTwo V P tag v s X).im = curvature V P tag v s X := by
  simp [termTwo,curvature,phase,drift,pow_two,Complex.mul_im]
  ring

def RealMarks := ∀ i d X, (Y V P tag v s i (d+1) X).im = 0

variable {V P tag v s} (r : RealMarks V P tag v s)
include r
omit [LinearOrder ι] [Countable α] [Fintype ι] in
lemma RealMarks.zero (i : Fin n) (X : ι → Colour.Triple) :
    (quadField V P tag v s i X).im = 0 := by
  rw [← Y_two]
  exact r i 1 X

omit [LinearOrder ι] [Countable α] [Fintype ι] in
lemma RealMarks.one (i : Fin n) (X : ι → Colour.Triple) :
    (firstTwo V P tag v s i X).im =
    drift V P tag v s X * cubic V P tag v s i X + curvature V P tag v s X * lead V P tag v s i X := by
  simp [firstTwo,Complex.mul_im,curvature_eq,r i 1 X,r i 2 X,r i 3 X,lead,cubic,drift,
    ← Y_two V P tag v s i]

omit [LinearOrder ι] [Countable α] [Fintype ι] in
lemma RealMarks.both (i k : Fin n) (X : ι → Colour.Triple) :
    (bothTwo V P tag v s i k X).im =
    drift V P tag v s X * (lead V P tag v s i X * cubic V P tag v s k X +
        cubic V P tag v s i X * lead V P tag v s k X) +
      curvature V P tag v s X * (lead V P tag v s i X * lead V P tag v s k X) := by
  simp [bothTwo,Complex.mul_im,Complex.mul_re,curvature_eq,r i 1 X,r i 2 X,r i 3 X,
    r k 1 X,r k 2 X,r k 3 X,lead,cubic,drift,← Y_two V P tag v s i,← Y_two V P tag v s k]

#print axioms RealMarks.both
end YMCS.Curvature.Jet.Response
end

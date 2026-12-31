import JetMomentControl
/-!
# Parity of the retained local jets

Reality is imposed only on the leading mark jets and the first bulk
jet. The second bulk jet may have an arbitrary imaginary part. The
normalized correction then has a single phase insertion.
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



structure RealPart : Prop where
  cubic : ∀ X, (U V P tag v s 1 X).im = 0
  mark2 : ∀ i X, (Y V P tag v s i 2 X).im = 0
  mark3 : ∀ i X, (Y V P tag v s i 3 X).im = 0
  mark4 : ∀ i X, (Y V P tag v s i 4 X).im = 0

def phase (X : ι → Colour.Triple) := (U V P tag v s 2 X).im

def lead (i : Fin n) (X : ι → Colour.Triple) := (quadField V P tag v s i X).re

variable {V P tag v s} (r : RealPart V P tag v s)
include r
omit [LinearOrder ι] [Countable α] [Fintype ι] in
lemma RealPart.quadratic (i : Fin n) (X : ι → Colour.Triple) :
    (quadField V P tag v s i X).im = 0 := by
  rw [← Y_two]
  exact r.mark2 i X

omit [LinearOrder ι] [Countable α] [Fintype ι] in
lemma RealPart.action (X : ι → Colour.Triple) :
    (termTwo V P tag v s X).im = phase V P tag v s X := by
  simp [termTwo,phase,pow_two,Complex.mul_im,r.cubic]

omit [LinearOrder ι] [Countable α] [Fintype ι] in
lemma RealPart.one (i : Fin n) (X : ι → Colour.Triple) :
    (firstTwo V P tag v s i X).im = phase V P tag v s X * lead V P tag v s i X := by
  simp [firstTwo,Complex.mul_im,r.cubic,r.action,r.mark2,r.mark3,r.mark4,lead,
    ← Y_two V P tag v s i]

omit [LinearOrder ι] [Countable α] [Fintype ι] in
lemma RealPart.both (i k : Fin n) (X : ι → Colour.Triple) :
    (bothTwo V P tag v s i k X).im =
      phase V P tag v s X * (lead V P tag v s i X * lead V P tag v s k X) := by
  simp [bothTwo,Complex.mul_im,Complex.mul_re,r.cubic,r.action,r.mark2,r.mark3,r.mark4,lead,
    ← Y_two V P tag v s i,← Y_two V P tag v s k]

#print axioms RealPart.both
end YMCS.Curvature.Jet.Response
end

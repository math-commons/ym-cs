import JumpVariance
/-!
# A reversible block update driven by an auxiliary compact space
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Matrix Finset
open scoped Topology Classical ComplexConjugate MatrixOrder ComplexOrder
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Torus.Bridge Torus.Bridge.Strip WilsonSlice

namespace Wall
variable {X G J : Type} [Fintype J] [TopologicalSpace X] [TopologicalSpace G]

namespace Jump
open Variance
variable {Y : Type} [TopologicalSpace Y]
variable {w : X → ℝ} {f g h : X → ℂ} {γ : ℝ}
structure Update (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] where
  swap : X × Y → X × Y
  smooth : Continuous swap
  flip : Function.Involutive swap
  rate : X × Y → ℝ
  cont : Continuous rate
  nn : ∀ z, 0 ≤ rate z
  same : ∀ z, rate (swap z) = rate z

namespace Update
variable (A : Update X Y)

def diff (f : X → ℂ) (z : X × Y) := f z.1 - f (A.swap z).1
def flux (g : X → ℂ) (z : X × Y) := (A.rate z : ℂ) * A.diff g z

lemma diff_cont (cf : Continuous f) : Continuous (A.diff f) :=
  (cf.comp continuous_fst).sub (cf.comp A.smooth.fst)

lemma flux_cont (cg : Continuous g) : Continuous (A.flux g) :=
  (Complex.continuous_ofReal.comp A.cont).mul (A.diff_cont cg)

lemma flip_flux (g : X → ℂ) (z : X × Y) : A.flux g (A.swap z) = - A.flux g z := by
  rw [flux,diff,A.same,A.flip,flux,diff,← mul_neg,neg_sub]

variable [MeasurableSpace Y]
  [CompactSpace X] [CompactSpace Y] [BorelSpace Y]
  [SecondCountableTopology X] [SecondCountableTopology Y]
  {σ : Measure Y} [IsFiniteMeasure σ]

def drift (σ : Measure Y) (g : X → ℂ) (x : X) := ∫ y, A.flux g (x,y) ∂σ
def image (σ : Measure Y) (w : X → ℝ) (g : X → ℂ) (x : X) :=
  A.drift σ g x / (w x : ℂ)

variable [T2Space X]

lemma drift_cont (cg : Continuous g) : Continuous (A.drift σ g) :=
  integrate_cont (A.flux_cont cg)

lemma image_cont (cw : Continuous w) (p : ∀ x, 0 < w x) (cg : Continuous g) :
    Continuous (A.image σ w g) :=
  (A.drift_cont cg).div (Complex.continuous_ofReal.comp cw)
    (fun x => Complex.ofReal_ne_zero.mpr (p x).ne')

omit [CompactSpace X] [SecondCountableTopology X]
    [CompactSpace Y] [BorelSpace Y] [SecondCountableTopology Y] [T2Space X] in
lemma unweight (σ : Measure Y) (p : ∀ x, 0 < w x) (g : X → ℂ) (x : X) :
    (w x : ℂ) * A.image σ w g x = A.drift σ g x :=
  mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (p x).ne')

end Update
end Jump

#print axioms Jump.Update.diff_cont
#print axioms Jump.Update.flux_cont
#print axioms Jump.Update.flip_flux
#print axioms Jump.Update.drift_cont
#print axioms Jump.Update.image_cont
#print axioms Jump.Update.unweight

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel

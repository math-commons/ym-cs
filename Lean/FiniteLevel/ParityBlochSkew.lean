import ParityBlochRealSpin
/-!
# Algebraic cancellation in the antisymmetric spin trace

The second Wilson symbol differs from the first by the sum of the
midpoint vertices times the three chord lengths. This makes all
three skew entries multiples of one polarized Jacobian.
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Block.Wilson.Bloch
open YMCS.Torus YMCS.Terminal.Band
open YMCS.Marked.FiniteLevel.MixedUV.Axial
open YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier hiding Color
variable {L : ℕ+}

def oriented (a : ℝ) (x u y : Triple) :=
  a*y 0*y 1*y 2 - x 0*u 0*y 1*y 2 - x 1*u 1*y 0*y 2 - x 2*u 2*y 0*y 1

def displaced (x h y : Triple) : Triple := fun i => x i + h i * y i

def skew (a : ℝ) (x u y h : Triple) (i j : Axis) :=
  let P := productPart a x (a + dot3 h u) (displaced x h y) u y
  P i j - P j i

set_option maxHeartbeats 1400000 in
theorem polarized (a : ℝ) (x u y h : Triple) :
    skew a x u y h 1 0 = -2 * oriented a x u y * h 2 ∧
    skew a x u y h 1 2 = 2 * oriented a x u y * h 0 ∧
    skew a x u y h 2 0 = 2 * oriented a x u y * h 1 := by
  refine ⟨?_,?_,?_⟩ <;>
    simp [skew,oriented,productPart,scalarPart,dot3,left,displaced,axisPart] <;> ring

def chord (p r : Triple) : Triple := fun i => 2 * Real.sin ((r i - p i) / 2)
def window (p r : Triple) : Triple := fun i => Real.cos ((r i - p i) / 2)

lemma trig_chord (a b : ℝ) :
    Real.sin b = Real.sin a + 2 * Real.sin ((b-a)/2) * Real.cos ((a+b)/2) ∧
    Real.cos b = Real.cos a - 2 * Real.sin ((b-a)/2) * Real.sin ((a+b)/2) := by
  let m := (a+b)/2
  let d := (b-a)/2
  have g : a = m - d := by unfold m d; ring
  have h : b = m + d := by unfold m d; ring
  rw [show Real.sin b = _ from (congrArg Real.sin h).trans (Real.sin_add _ _),
    show Real.sin a = _ from (congrArg Real.sin g).trans (Real.sin_sub _ _),
    show Real.cos b = _ from (congrArg Real.cos h).trans (Real.cos_add _ _),
    show Real.cos a = _ from (congrArg Real.cos g).trans (Real.cos_sub _ _)]
  unfold m d
  constructor <;> ring

lemma sine_displaced (p r : Triple) :
    sine r = displaced (sine p) (chord p r) (cosine (middle p r)) :=
  funext fun i => (trig_chord (p i) (r i)).1

lemma even_displaced (p r : Triple) :
    even r = even p + dot3 (chord p r) (sine (middle p r)) := by
  unfold even dot3 chord sine middle
  rw [(trig_chord (p 0) (r 0)).2,(trig_chord (p 1) (r 1)).2,
    (trig_chord (p 2) (r 2)).2]
  ring

#print axioms polarized
#print axioms sine_displaced
#print axioms even_displaced
end YMCS.Curvature.Block.Wilson.Bloch
end

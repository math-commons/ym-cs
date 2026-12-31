import ParityBlochSkew
/-!
# Common scalar of the transverse spin response

At coincident momenta the scalar is exactly the radial integrand
with the sign and multiplicity used in the positive slope.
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

def density (p r : Triple) :=
  -4 * oriented (even p) (sine p) (sine (middle p r)) (cosine (middle p r)) /
    (mass p * mass r)

lemma density_self (p : Triple) : density p p = -4 * radial p := by
  have e : middle p p = p := by funext i; rw [middle]; ring
  rw [density,e,radial,oriented,jac,mass]
  ring

lemma spin_difference (p r : Triple) (i j : Axis) :
    spinPair p r i j - spinPair r p i j =
      2 * skew (even p) (sine p) (sine (middle p r)) (cosine (middle p r)) (chord p r) i j /
        (mass p * mass r) := by
  rw [spin_swap p r,spinPair,spinPair,← sub_div,← mul_sub,skew,
    ← even_displaced,← sine_displaced]

theorem spin_chord (p r : Triple) :
    spinPair p r 1 0 - spinPair r p 1 0 = density p r * chord p r 2 ∧
    spinPair p r 1 2 - spinPair r p 1 2 = -density p r * chord p r 0 ∧
    spinPair p r 2 0 - spinPair r p 2 0 = -density p r * chord p r 1 := by
  obtain ⟨a,b,c⟩ := polarized (even p) (sine p) (sine (middle p r))
    (cosine (middle p r)) (chord p r)
  simp only [spin_difference,a,b,c,density]
  constructor
  · ring
  constructor <;> ring

def mixedSpin (p r : Triple) :=
  -(chord p r 2)^2 * spinPair p r 1 0 +
  chord p r 2 * chord p r 0 * spinPair p r 1 2 +
  chord p r 1 * chord p r 2 * spinPair p r 2 0 -
  chord p r 1 * chord p r 0 * spinPair p r 2 2

lemma chord_swap (p r : Triple) (i : Axis) : chord r p i = -chord p r i := by
  rw [chord,chord,← neg_sub (r i),neg_div,Real.sin_neg,mul_neg]

theorem mixed_skew (p r : Triple) :
    mixedSpin p r - mixedSpin r p =
      -density p r * chord p r 2 * dot3 (chord p r) (chord p r) := by
  obtain ⟨a,b,c⟩ := spin_chord p r
  simp only [mixedSpin,chord_swap p r,spin_swap p r 2 2,dot3]
  linear_combination -(chord p r 2)^2 * a + (chord p r 2 * chord p r 0) * b +
    (chord p r 1 * chord p r 2) * c

#print axioms density_self
#print axioms spin_chord
#print axioms mixed_skew
end YMCS.Curvature.Block.Wilson.Bloch
end

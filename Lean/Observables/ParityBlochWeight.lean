import ParityBlochAverage
/-!
# A smooth periodic multiplier of the centered derivative

Products of half-angle cosines with midpoint sines and cosines are
arithmetic averages at the two fermion momenta. This form has no
choice of representative at all. Only the two gapped Wilson
denominators appear in the scalar.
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

def windows (p r : Triple) := window p r 0 * window p r 1 * window p r 2

def sinMean (p r : Triple) : Triple := fun i => (sine p i + sine r i) / 2
def cosMean (p r : Triple) : Triple := fun i => (cosine p i + cosine r i) / 2

def scalar (p r : Triple) :=
  -4 * oriented (even p) (sine p) (sinMean p r) (cosMean p r) / (mass p * mass r)

lemma trig_window (a b : ℝ) :
    (Real.sin a + Real.sin b)/2 = Real.sin ((a+b)/2) * Real.cos ((b-a)/2) ∧
    (Real.cos a + Real.cos b)/2 = Real.cos ((a+b)/2) * Real.cos ((b-a)/2) := by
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

lemma sinMean_eq (p r : Triple) (i : Axis) :
    sinMean p r i = sine (middle p r) i * window p r i :=
  (trig_window (p i) (r i)).1

lemma cosMean_eq (p r : Triple) (i : Axis) :
    cosMean p r i = cosine (middle p r) i * window p r i :=
  (trig_window (p i) (r i)).2

theorem scalar_eq (p r : Triple) : scalar p r = windows p r * density p r := by
  simp only [scalar,oriented,sinMean_eq,cosMean_eq,windows,density]
  ring

theorem scalar_self (p : Triple) : scalar p p = -4 * radial p := by
  rw [scalar_eq,density_self]
  simp [windows,window]

lemma scalar_symm (p r : Triple) : scalar r p = scalar p r := by
  have a : oriented (even r) (sine r) (sine (middle p r)) (cosine (middle p r)) =
      oriented (even p) (sine p) (sine (middle p r)) (cosine (middle p r)) := by
    rw [even_displaced p r,sine_displaced p r]
    simp only [oriented,displaced,dot3]
    ring
  simp only [scalar_eq,windows,window_swap p r,density,middle_swap p r,a,mul_comm (mass r)]

theorem tied.reduced_eq {k : Grid L} {p r : Triple} (h : tied p r k) :
    reduced k p r = -Fourier.centered L k.2.2 * scalar p r / (stiffness k:ℂ) := by
  have e : Fourier.centered L k.2.2 = Complex.I * chord p r 2 * window p r 2 :=
    h.centered 2
  rw [reduced,e,scalar_eq,windows,frame]
  push_cast
  ring

#print axioms scalar_eq
#print axioms scalar_self
#print axioms scalar_symm
#print axioms tied.reduced_eq
end YMCS.Curvature.Block.Wilson.Bloch
end

import CurlBasis
/-!
# Position-space real Gaussian links and their averaged mixed clover
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
open FiveBox
open FiveBox.Momentum (angle)
variable {N n i j m k : ℕ} {s : ℝ}

open ProbabilityTheory
open scoped RealInnerProductSpace
variable {v w : Rows} {c d : Color} {t u : ℕ}

open Torus
variable {L : ℕ+}

variable {a b : Axis} {x : Point L}

def link (L : ℕ+) (z : Noise L) (c : Color) : Links L ℝ :=
    fun x a => ⟪z,linkVector L c x a⟫

def magnetic (A : Links L ℝ) (x : Point L) (a : Axis) :=
    leaves A x (a+1) (a+2) / 4

def stress (A : Color → Links L ℝ) (x : Point L) :=
    ∑ c, magnetic (A c) x 0 * magnetic (A c) x 1

lemma leaf_vector (h : ∀ r : Mode L, leaves (mono L r) (alongZ L t) a b =
    4 * modeRay v L t r) (c : Color) :
    leaves (linkVector L c) (alongZ L t) a b = (4:ℕ) • vector v L t c := by
  apply PiLp.ext
  intro r
  rw [link_trace,h]
  simp [vector]

lemma leaf_scalar (h : ∀ r : Mode L, leaves (mono L r) (alongZ L t) a b =
    4 * modeRay v L t r) (c : Color) (z : Noise L) :
    leaves (link L z c) (alongZ L t) a b / 4 = ⟪vector v L t c,z⟫ := by
  let f := (innerSL ℝ z).toAddMonoidHom
  change leaves (fun y d => f (linkVector L c y d)) (alongZ L t) a b / 4 = _
  rw [← leaves_map,leaf_vector h,map_nsmul,real_inner_comm]
  change (4:ℕ) • ⟪z,vector v L t c⟫ / 4 = _
  simp

lemma magnetic_x (t : ℕ) (c : Color) (z : Noise L) :
    magnetic (link L z c) (alongZ L t) 0 = ⟪vector rowX L t c,z⟫ :=
  leaf_scalar (fun r => along_x r t) c z

lemma magnetic_y (t : ℕ) (c : Color) (z : Noise L) :
    magnetic (link L z c) (alongZ L t) 1 = ⟪vector rowY L t c,z⟫ :=
  leaf_scalar (fun r => along_y r t) c z

theorem stress_eq (t : ℕ) (z : Noise L) :
    stress (link L z) (alongZ L t) = axialField L t z := by
  simp only [stress,magnetic_x,magnetic_y,axialField,mixed,bil]

#print axioms leaf_scalar
#print axioms magnetic_x
#print axioms magnetic_y
#print axioms stress_eq

end YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier

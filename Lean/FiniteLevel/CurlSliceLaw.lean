import CurlTransport
/-!
# Any isometric linear slice covering all curls has the same Gaussian comparison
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

variable {y : Point L} {r : Grid L}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

lemma form_same {A C : Config L} (h : flat (A-C)) (B : Config L) : form A B = form C B := by
  have e (d : Color) (x : Point L) (a b : Axis) : face (A d) x a b = face (C d) x a b := by
    have w := h d x a b
    simp only [face,Pi.sub_apply] at w
    unfold face
    linarith only [w]
  simp only [form,energy,e]

structure Slice (B : E →L[ℝ] Config L) : Prop where
  covers : ∀ A, ∃ z, flat (A - B z)
  isometry : ∀ z w, form (B z) (B w) = ⟪z,w⟫

variable {B : E →L[ℝ] Config L}

theorem Slice.tests (p : Slice B) : MaxwellTests ((stdGaussian E).map B) := by
  intro F h
  let R := F.comp B
  let w : E := (InnerProductSpace.toDual ℝ E).symm R
  have e (z : E) : F (B z) = ⟪w,z⟫ := by
    rw [show w = (InnerProductSpace.toDual ℝ E).symm R from rfl,InnerProductSpace.toDual_symm_apply]
    rfl
  constructor
  · rw [integral_map B.continuous.aemeasurable F.continuous.aestronglyMeasurable]
    exact integral_strongDual_stdGaussian R
  refine ⟨B w,?_,?_⟩
  · intro A
    obtain ⟨z,g⟩ := p.covers A
    have t := h _ g
    rw [map_sub] at t
    rw [form_same g,p.isometry,real_inner_comm,← e,sub_eq_zero.mp t]
  rw [integral_map (f:=fun A => F A * F A) B.continuous.aemeasurable
    (F.continuous.mul F.continuous).aestronglyMeasurable]
  simp only [e]
  exact gaussian_inner _ _

theorem Slice.same_law (p : Slice B) :
    ((stdGaussian E).map B).map (curvature L) = (law L).map (curvature L) := by
  letI : IsGaussian ((stdGaussian E).map B) :=
    (IsGaussian.hasGaussianLaw_id.map B).isGaussian_map
  exact p.tests.flux

theorem Slice.lower (p : Slice B) (e : L.val = 8*m*n) (a : 0 < m) (b : 2 ≤ n) :
    threshold ≤ (n:ℝ)^6 * ∫ z, observable L n (B z) ∂stdGaussian E := by
  letI : IsGaussian ((stdGaussian E).map B) :=
    (IsGaussian.hasGaussianLaw_id.map B).isGaussian_map
  have u := p.tests.lower e a b
  rw [integral_map B.continuous.aemeasurable (continuous_pair L n).aestronglyMeasurable] at u
  exact u

#print axioms form_same
#print axioms Slice.tests
#print axioms Slice.same_law
#print axioms Slice.lower

end YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier

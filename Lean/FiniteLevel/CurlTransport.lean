import CurlCharacteristic
/-!
# Transport of the full plaquette law and the axial pair to other Gaussian gauges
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

abbrev Flux (L : ℕ+) := Color → Point L → Axis → Axis → ℝ

def curvature (L : ℕ+) : Config L →L[ℝ] Flux L :=
  LinearMap.toContinuousLinearMap {
    toFun := fun A c x a b => face (A c) x a b
    map_add' := by
      intro A B
      funext c x a b
      simp only [face,Pi.add_apply]
      abel
    map_smul' := by
      intro r A
      funext c x a b
      simp only [face,Pi.smul_apply,RingHom.id_apply,smul_eq_mul]
      ring }

def fieldOf (J : Flux L) (c : Color) (x : Point L) (i : Axis) :=
    (∑ s : Bool, ∑ t : Bool, J c (back (back x (i+2) t) (i+1) s) (i+1) (i+2)) / 4

def productOf (J : Flux L) (x : Point L) := ∑ c, fieldOf J c x 0 * fieldOf J c x 1

def pairOf (L : ℕ+) (n : ℕ) (J : Flux L) := productOf J (alongZ L n) * productOf J 0

lemma pair_comp (A : Config L) (n : ℕ) : pairOf L n (curvature L A) = observable L n A := rfl

lemma continuous_pairOf (L : ℕ+) (n : ℕ) : Continuous (pairOf L n) := by
  unfold pairOf productOf fieldOf
  fun_prop

variable {μ : Measure (Config L)} [IsGaussian μ]

theorem MaxwellTests.flux (h : MaxwellTests μ) :
    μ.map (curvature L) = (law L).map (curvature L) :=
  h.equal _ fun _ g => funext fun c => funext fun x =>
    funext fun a => funext fun b => g c x a b

lemma MaxwellTests.mixed (h : MaxwellTests μ) (n : ℕ) :
    (∫ A, observable L n A ∂μ) = ∫ A, observable L n A ∂law L := by
  have m : Measurable (curvature L) := by
    change Measurable (fun A : Config L => fun c x a b => face (A c) x a b)
    unfold face
    fun_prop
  have e (ν : Measure (Config L)) : (∫ J, pairOf L n J ∂ν.map (curvature L)) =
      ∫ A, observable L n A ∂ν :=
    integral_map (f:=pairOf L n) m.aemeasurable (continuous_pairOf L n).aestronglyMeasurable
  rw [← e μ,h.flux,e]

theorem MaxwellTests.lower (h : MaxwellTests μ) (e : L.val = 8*m*n)
    (a : 0 < m) (b : 2 ≤ n) :
    threshold ≤ (n:ℝ)^6 * ∫ A, observable L n A ∂μ := by
  rw [h.mixed]
  exact reading_lower e a b

#print axioms pair_comp
#print axioms MaxwellTests.flux
#print axioms MaxwellTests.mixed
#print axioms MaxwellTests.lower

end YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier

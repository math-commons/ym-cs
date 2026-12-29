import WallMoving
/-!
# The exact variance expansion for a centered approximate Poisson image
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
variable [MeasurableSpace X] [CompactSpace X] [BorelSpace X] {ν : Measure X} [IsFiniteMeasure ν]
variable {w : X → ℝ} {f g h : X → ℂ} {γ : ℝ}
def realPair (a b : ℂ) := (a * conj b).re

lemma difference (a b : ℂ) :
    ‖a-b‖^2 = ‖a‖^2 + ‖b‖^2 - 2*realPair a b := by
  simp only [Complex.sq_norm,Complex.normSq_sub,realPair]

lemma young (a b : ℂ) (γ : ℝ) :
    2*γ * realPair a b ≤ ‖a‖^2 + γ^2 * ‖b‖^2 := by
  have t : 0 ≤ ‖a - (γ:ℂ) * b‖^2 := sq_nonneg _
  rw [difference,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs] at t
  have e : realPair a ((γ:ℂ) * b) = γ * realPair a b := by
    rw [realPair,map_mul,Complex.conj_ofReal,mul_left_comm a,Complex.re_ofReal_mul,realPair]
  rw [e] at t
  linarith only [t]

omit [MeasurableSpace X] [CompactSpace X] [BorelSpace X] in
lemma pair_cont (a : Continuous f) (b : Continuous h) :
    Continuous (fun x => realPair (f x) (h x)) :=
  Complex.continuous_re.comp (a.mul (continuous_star.comp b))

def bilinear (ν : Measure X) (w : X → ℝ) (f h : X → ℂ) :=
  ∫ x, w x * realPair (f x) (h x) ∂ν

lemma centered_expansion (cw : Continuous w) (cf : Continuous f) (ch : Continuous h)
    (z : (∫ x, (w x : ℂ) * h x ∂ν) = 0) :
    spread ν w (fun x => f x - h x) =
      spread ν w f + spread ν w h - 2 * (∫ x, w x ∂ν) * bilinear ν w f h := by
  have i (u : X → ℂ) (c : Continuous u) :
      Integrable (fun x => (w x : ℂ) * u x) ν :=
    ((Complex.continuous_ofReal.comp cw).mul c).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have j (u : X → ℂ) (c : Continuous u) :
      Integrable (fun x => w x * ‖u x‖^2) ν := continuous_int (cw.mul (c.norm.pow 2))
  have k : Integrable (fun x => w x * realPair (f x) (h x)) ν :=
    continuous_int (cw.mul (pair_cont cf ch))
  have y (x) : w x * ‖f x-h x‖^2 =
      w x * ‖f x‖^2 + w x * ‖h x‖^2 - 2 * (w x * realPair (f x) (h x)) := by
    rw [difference]
    ring
  have i₁ : Integrable (fun x => w x * ‖f x‖^2 + w x * ‖h x‖^2) ν :=
    (j f cf).add (j h ch)
  have i₂ : Integrable (fun x => 2 * (w x * realPair (f x) (h x))) ν := k.const_mul 2
  simp only [spread,y,mul_sub,integral_sub (i f cf) (i h ch),z,sub_zero,norm_zero,
    integral_sub i₁ i₂,integral_add (j f cf) (j h ch),
    integral_const_mul,bilinear]
  ring

end Jump

#print axioms Jump.difference
#print axioms Jump.young
#print axioms Jump.pair_cont
#print axioms Jump.centered_expansion

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel

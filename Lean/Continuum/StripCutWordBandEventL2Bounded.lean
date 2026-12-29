import StripCutWordBandEventL2Affine
/-! A variance certificate for unit masks applies to every bounded measurable real function, with no loss in the constant. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

open LimitRank
namespace Strip
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

namespace Cutoff
variable {W : ℕ → ℕ → ℝ} {φ ψ : ℕ → ℕ} {a : ℝ} {u v : ℕ → ℝ} {μ h : ℝ} {Y : ℕ → ℝ}
namespace Words
open Mixed
namespace Band
open YMCS.StripPrice.Cut (Mat)
open Bridge.Chart
open MeasureTheory
open scoped Classical ComplexOrder ComplexConjugate MatrixOrder
variable {H : Panel} {m n s d : ℕ} {η κ : ℝ}
namespace Event
open Bridge WilsonSlice Bridge.Plane YMCS.Torus.Bridge.Strip
open Vacuum.Forest.Coupling Vacuum.Comparison
open MeasureTheory.SignedMeasure
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {ν : SignedMeasure X}
namespace Density
variable {ρ : Measure X} {w g : X → ℝ} {c : ℝ}

lemma affine_score (a : Integrable w ρ) (z : (∫ x, w x ∂ρ) = 0)
    (f : Mask X) (k b : ℝ) :
    score ρ w (fun x => k*f.f x+b) = k*score ρ w f.f := by
  have y : Integrable (fun x => f.f x*w x) ρ := integral_mask measurable_id a f
  unfold score
  simp only [add_mul,mul_assoc]
  rw [integral_add (y.const_mul _) (a.const_mul _),integral_const_mul,integral_const_mul,z,
    mul_zero,add_zero]

def scaleMask (h : Measurable g) {b : ℝ} (p : 0 < b) (y : ∀ x, |g x| ≤ b) : Mask X :=
  ⟨fun x => (g x+b)/(2*b),by fun_prop,
    fun x => div_nonneg (by linarith only [(abs_le.mp (y x)).1]) (by positivity),
    fun x => (div_le_one (by positivity)).mpr (by linarith only [(abs_le.mp (y x)).2])⟩

theorem Controls.bounded [IsProbabilityMeasure ρ] (e : Controls ρ w c)
    (a : Integrable w ρ) (z : (∫ x, w x ∂ρ) = 0)
    (h : Measurable g) {b : ℝ} (p : 0 < b) (y : ∀ x, |g x| ≤ b) :
    score ρ w g ^ 2 ≤ spread ρ g * c := by
  let f := scaleMask h p y
  have q : g = fun x => 2*b*f.f x + (-b) := by
    funext x
    dsimp only [f,scaleMask]
    rw [mul_div_cancel₀ _ (by positivity : 2*b ≠ 0)]
    ring
  rw [q,affine_score a z,affine_spread,mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left (e f) (sq_nonneg _)

end Density

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end

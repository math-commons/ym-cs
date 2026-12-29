import StripCutWordBandFlexible
/-! On every selected word space the operator bound is equivalent to exponential decay uniform over all comparison words, at the very same rate. -/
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
open Reconstruct
variable {g : ℝ} {k : ℤ} {α L : ℕ → ℝ} {D : ℕ → ℕ → ℕ} {H₀ : ℕ → ℝ}
    {A : Law} {C₀ : ℕ → Law} {U : ListWords α R L D}
variable {ι : ℕ → ℕ} {i : ℕ}

variable {m₀ : ℝ}

def UniformCross (g : ℝ) (k : ℤ) (U : ListWords α R L D) (H : ℕ → ℝ)
    (ψ φ : ℕ → ℕ) (m : ℝ) :=
  ∀ i, ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ, ∀ᶠ a in atTop, ∀ᶠ t in atTop, ∀ V,
    |mixedSpeed g k U H ψ φ i r a t V| < C*exp (-m)^(2*r)

lemma same_rate {q x : ℝ} (p : 0 < q) (a : 0 < C)
    (h : x^2 < C*q^(2*(2*r))) : |x| < Real.sqrt C*q^(2*r) := by
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [sq_abs,mul_pow,Real.sq_sqrt a.le,← pow_mul,mul_comm (2*r)]
  exact h

theorem Late.uniform_gap (v : Late g k U H₀ ψ φ A Nat.succ) (w : Scales α R g L ψ φ)
    (a : ∀ s, T s (origin A 0) = origin A 0) (b : 0 < m₀) :
    Gap A m₀ ↔ UniformCross g k U H₀ ψ φ m₀ := by
  constructor
  · intro h i
    obtain ⟨C,p,t⟩ := (v.decays w h).2 i
    refine ⟨Real.sqrt C,by positivity,fun r => ?_⟩
    filter_upwards [t (2*r),w.cross k U H₀ i r] with x e f
    filter_upwards [e,f] with j u z
    exact fun V => same_rate (exp_pos _) p ((z V).trans_lt u)
  intro h
  refine (v.speed_gap w a b).mpr fun i => ?_
  obtain ⟨C,p,t⟩ := h i
  refine ⟨C,p,fun r => ?_⟩
  filter_upwards [t r] with x e
  filter_upwards [e] with j y
  exact lt_of_le_of_lt (le_abs_self _) (y (U i (φ x) (ψ j)))

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end

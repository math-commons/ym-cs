import StripCutWordBandPrefactor
/-! No fitted prefactor in either the nonnegative or the adaptive signed test. Mesh and volume thresholds may still depend on the original word and delay. -/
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

def Envelope (g : ℝ) (k : ℤ) (U : ListWords α R L D) (H : ℕ → ℝ)
    (ψ φ : ℕ → ℕ) (m : ℝ) :=
  ∀ i r, ∀ ε > 0, ∀ᶠ a in atTop, ∀ᶠ j in atTop, ∀ V,
    |mixedSpeed g k U H ψ φ i r a j V| < exp (-m)^(2*r)+ε

theorem Late.envelope (v : Late g k U H₀ ψ φ A Nat.succ) (w : Scales α R g L ψ φ)
    (a : ∀ s, T s (origin A 0) = origin A 0) (b : 0 < m₀) :
    Gap A m₀ ↔ Envelope g k U H₀ ψ φ m₀ := by
  constructor
  · intro h i r ε p
    have c := v.cost_envelope w h i (2*r) (pow_pos p 2)
    filter_upwards [c,w.cross k U H₀ i r] with x u f
    filter_upwards [u,f] with j t y
    intro V
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [sq_abs]
    refine ((y V).trans_lt t).trans_le ?_
    rw [show 2*(2*r)=2*r*2 by omega,pow_mul]
    nlinarith only [mul_nonneg (pow_pos (exp_pos (-m₀)) (2*r)).le p.le]
  intro h
  refine (v.uniform_gap w a b).mpr fun i => ⟨2,by norm_num,fun r => ?_⟩
  have l := h i r _ (pow_pos (exp_pos (-m₀)) (2*r))
  rwa [← two_mul] at l

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end

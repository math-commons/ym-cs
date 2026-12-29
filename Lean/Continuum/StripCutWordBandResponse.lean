import StripCutWordBandThrough
/-! Signed one-step response against the second difference. Backward modes cannot give a false positive. -/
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

def response (s : ℕ) (δ K v₀ v₁ v₂ : ℝ) :=
  δ*(s*(v₀-v₁) - δ/4*v₀ - (s:ℝ)^2*(v₀+v₂-2*v₁)/K)

lemma response_ratio {q : ℝ} (p : 0 ≤ q) (e : 0 ≤ δ) (a : 0 < K)
    (b : 2*K ≤ (s:ℝ)) (r : 0 < s) :
    response s δ K 1 q (q^2) ≤ exp (8*K) * (q^(2*s-1)*(1-q^s)^2) := by
  let x := (s:ℝ)*(1-q)
  rw [show response s δ K 1 q (q^2) = δ*(x-δ/4-x^2/K) by unfold x response; ring]
  have c : 0 ≤ x^2/K := by positivity
  have o : 0 ≤ exp (8*K) * (q^(2*s-1)*(1-q^s)^2) := by positivity
  by_cases y : q ≤ 1
  · by_cases v : x ≤ K
    · refine le_trans ?_ (through p y v b r)
      change _ ≤ x^2
      nlinarith only [sq_nonneg (x-δ/2),mul_nonneg e c]
    have f := le_of_not_ge v
    have m : x ≤ x^2/K := (le_div_iff₀ a).mpr (by nlinarith only [f,a])
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos e (by linarith only [m,e])) o
  have u : x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith)
  exact le_trans (mul_nonpos_of_nonneg_of_nonpos e (by linarith only [u,c,e])) o

lemma response_scale (s : ℕ) (δ K u v w t : ℝ) :
    response s δ K (t*u) (t*v) (t*w) = t * response s δ K u v w := by
  unfold response
  ring

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end

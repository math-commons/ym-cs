import LevelEvenAlign
/-!
# A fixed fraction of the terminal coupling pays both initial and late errors
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Level

open Filter Real YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open scoped Topology
variable {k m j : ℕ} {A δ : ℝ}


open YMCS.Torus SiteCut SiteCut.Positive
variable {B : Schedule} {s : Shape3} {r : ℝ}


def speed (g : Grid A δ k m) (σ : ℝ) := σ * betaAt g.scheme 0

variable {σ : ℝ}

theorem top_product (g : Grid A δ k m) :
    π * ratio A δ k * betaAt g.scheme 0 = k := by
  have a := g.uniform
  have b : 0 < π * ratio A δ k := mul_pos Real.pi_pos
    (lt_of_lt_of_le (half_pos g.small) a.1)
  rw [betaAt,g.coupling,pow_zero,mul_one,mul_div_cancel₀ _ b.ne']

theorem speed_price (g : Grid A δ k m) (p : 0 < σ) (w : 32*σ ≤ r) :
    0 < speed g σ ∧ 16*(π*δ)*speed g σ ≤ k*r := by
  have a : 0 < betaAt g.scheme 0 := by
    unfold betaAt beta
    have := g.scheme.spacing_pos 0
    positivity
  refine ⟨mul_pos p a,?_⟩
  have b : π*δ ≤ 2*(π*ratio A δ k) := by
    linarith only [mul_le_mul_of_nonneg_left g.uniform.1 Real.pi_pos.le]
  have d := mul_le_mul_of_nonneg_right b (mul_pos p a).le
  have v := mul_le_mul_of_nonneg_right w (Nat.cast_nonneg k)
  have z := congrArg (fun x => x*σ) (top_product g)
  unfold speed
  linarith only [d,v,z]

theorem speed_late (p : 0 < σ) (b : π*δ ≤ 1) (w : π*δ ≤ allowance r) (C : ℝ) :
    ∀ᶠ k : ℕ in atTop, ∀ g : Grid A δ k m, C + 9*log (k:ℝ) ≤ speed g σ := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (affine C 9 p)]
    with k a
  intro g
  exact le_trans a (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (priced g b w 0).1 p.le)

theorem speed_initial (g : Grid A δ k m) (j : ℕ) (σ : ℝ) :
    (m:ℝ)^j*speed g σ = σ * betaAt g.scheme j := by
  rw [speed,betaAt,betaAt,g.coupling,g.coupling]
  ring

#print axioms top_product
#print axioms speed_price
#print axioms speed_late
#print axioms speed_initial

end YMCS.Level

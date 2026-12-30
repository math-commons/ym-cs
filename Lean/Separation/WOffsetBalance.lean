import WOffsetMesh
/-! Optimization of the strip estimate at exponent 1/(1+θ). -/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Torus.WilsonLoop.Time.Separation
open LatticePaths Vacuum Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut YMCS.Marked
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open Profile
variable {N : Shape} {β : ℝ} {k r n a b : ℕ}

variable {θ x c f : ℝ} {R h : ℤ} {L : ℕ}

lemma balanced (a : 0 ≤ θ) (b : θ < 1) (u : 0 < c) (p : 0 < f)
    (h : (n:ℝ) ≤ 2/f) :
    charge θ (n/c) * f^(1+θ) ≤ charge θ (2/c) * f := by
  have t : (n:ℝ)/c*f ≤ 2/c := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right ((le_div_iff₀ p).mp h) u.le
  have e := Real.rpow_le_rpow (show 0 ≤ (n:ℝ)/c*f by positivity) t a
  rw [Real.mul_rpow (by positivity) p.le] at e
  rw [Real.rpow_add p,Real.rpow_one,charge,charge]
  have z : 0 < 1-θ := by linarith
  have w := mul_le_mul_of_nonneg_left e (show 0 ≤ 40*Real.exp θ*f/(1-θ) by positivity)
  simp only [div_eq_mul_inv] at w ⊢
  linarith only [w]

def holderCost (θ c : ℝ) := 4*modulus θ c + 4*charge θ (2/c)

lemma optimize (a : 0 ≤ θ) (b : θ < 1) (u : 0 < c) (v : 0 < x) (w : x ≤ 1)
    (r : 1/(L:ℝ) ≤ 2*x) :
    ∃ n : ℕ, 1 ≤ n ∧
      4*modulus θ c/n + 2*charge θ (n/c)/L ≤ holderCost θ c * x ^ exponent θ := by
  let f := x ^ exponent θ
  have p : 0 < f := by unfold f;positivity
  have t : f ≤ 1 := Real.rpow_le_one v.le w (by unfold exponent;positivity)
  obtain ⟨n,l,s,g⟩ := smear_steps p t
  have j := balanced a b u p g
  rw [show f^(1+θ) = x from factor_step a v] at j
  have m := mul_le_mul_of_nonneg_left s (modulus_pos (θ:=θ) u).le
  have d : 0 ≤ charge θ (n/c) := by
    have : 0 < 1-θ := by linarith
    unfold charge
    positivity
  have e := mul_le_mul_of_nonneg_left r d
  refine ⟨n,l,?_⟩
  change _ ≤ holderCost θ c * f
  unfold holderCost
  simp only [div_eq_mul_inv] at m e j ⊢
  linarith only [m,e,j]

#print axioms optimize

end YMCS.Torus.WilsonLoop.Time.Separation

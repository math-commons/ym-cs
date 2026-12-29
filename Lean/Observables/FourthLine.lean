import FourthPower

/-!
# A tangent bound between the eighth, ninth and twelfth powers
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.Fourth
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
variable {F : Box} {x y z t s K L R ε δ α μ : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {X : ℕ → ℝ} {f : ℝ → ℝ}
open YMCS.Marked InfiniteBox
variable {l d : ℕ} {S : ℝ}
variable {a b c e u₀ v₀ : ℝ}

lemma tangent (x y : ℝ) (p : 0 ≤ x) (q : 0 ≤ y) :
    4*x^3*y^9 ≤ 3*x^4*y^8 + y^12 := by
  have a : 0 ≤ (y-x)^2*(y^2+2*x*y+3*x^2)*y^8 := by positivity
  linarith only [a]

lemma power_line (p : 0 ≤ x) (t : ℝ) :
    4 * exp z * x^(3*t) ≤ 3*exp (4*z/3)*x^(8*t/3) + x^(4*t) := by
  have e := tangent (exp (z/3)) (x^(t/3)) (exp_pos _).le (rpow_nonneg p _)
  rw [← exp_nat_mul,← exp_nat_mul,← Real.rpow_mul_natCast p,← Real.rpow_mul_natCast p,
    ← Real.rpow_mul_natCast p] at e
  push_cast at e
  ring_nf at e ⊢
  exact e

lemma line (h : HeatList f X) (p : 0 < t) (z : ℝ) :
    4 * exp z * exp (f (3*t)) ≤ 3 * exp (4*z/3) * exp (f (8*t/3)) + exp (f (4*t)) :=
  hasSum_le (fun i => power_line (h.1 i) t)
    ((h.2.2 (3*t) (by positivity)).mul_left _)
    (((h.2.2 (8*t/3) (by positivity)).mul_left _).add (h.2.2 (4*t) (by positivity)))

#print axioms tangent
#print axioms power_line
#print axioms line

end YMCS.Five.Exterior.Slab.Fourth

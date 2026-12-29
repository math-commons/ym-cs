import PeakFlatQuarter
/-!
# Dyadic summation uses only a local second-difference energy price
-/
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped Classical RealInnerProductSpace Matrix.Norms.L2Operator
namespace YMCS.Peak.Lattice
open YMCS.Torus YMCS.Torus.Vacuum
open YMCS.Torus.Vacuum.Colour YMCS.Peak.Shift
variable {M : Shape} {h c b r : ℝ} {U : Field M} {x y : Site M} {i j : Axis} {g : SU}
variable {v : Sections M}
variable {V : Axis → Sections M} {δ m : ℝ}
variable {n : ℕ} {t q l : ℝ} {J : Uniform M →ₗ[ℝ] Uniform M} {W : Axis → Uniform M}
open YMCS.Torus.Prediction
variable {F : Axis → Uniform M} {χ ζ : Site M → ℝ} {p : ℝ} {v₀ : Uniform M}
variable {R L s a : ℝ} {ρ : Site M → ℝ} {C : ℝ → Uniform M → ℝ}
variable {A T : Finset (Site M)} {ω : List Axis}
variable {N k u : ℕ}
variable {o : Site M} {d₀ : ℝ}
variable {K G : ℝ} {w : Uniform M}
variable {α β : Type} [Fintype α] [Fintype β]

def Second (w : Uniform M) (x : Site M) (h s K : ℝ) :=
  ∀ n : ℕ, 0 < n → (n:ℝ)*h ≤ s → ∀ y, Hops h (6*(n*h)) y →
    h^3*mass (radius h x) (6*(n*h)) (bounce y w) ≤
      (n*h)^3 * (2*K*fourth (n*h))^2

lemma Second.difference (f : Second w x h s K) (hk : 0 ≤ K) (hh : 0 < h)
    (wide : Wide M h s) (hn : 0 < n) (a : n*h ≤ s) :
    ‖tentMean (2*n) w x - tentMean n w x‖ ≤ K*fourth (n*h) := by
  apply one_scale
  intro i j
  rw [← mul_assoc]
  have b : Wide M h (n*h) := fun i => a.trans (wide i)
  exact tent_pack hh hn b (mul_nonneg (by positivity) (fourth_nonneg _))
    (f n hn a _ (split_hops M hh hn i j))

theorem Second.dyadic (f : Second w x h s K) (hk : 0 ≤ K) (hh : 0 < h)
    (wide : Wide M h s) (k : ℕ) (a : (2:ℝ)^k*h ≤ s) :
    ‖tentMean (2^k) w x - w x‖ ≤ 8*K*fourth (2^k*h) := by
  induction k with
  | zero =>
    rw [pow_zero,tent_one,sub_self,norm_zero]
    exact mul_nonneg (by positivity) (fourth_nonneg _)
  | succ k ih =>
    rw [pow_succ',mul_assoc] at a
    rw [pow_succ',pow_succ',mul_assoc _ ((2:ℝ)^k)]
    have b : 2^k*h ≤ s := by linarith only [a,show 0 ≤ (2:ℝ)^k*h by positivity]
    have y := f.difference hk hh wide (n:=2^k) (by positivity) (by simpa using b)
    push_cast at y
    exact (norm_sub_le_norm_sub_add_norm_sub _ (tentMean (2^k) w x) _).trans
      ((add_le_add y (ih b)).trans (fourth_gap (by positivity) hk))

#print axioms Second.difference
#print axioms Second.dyadic

end YMCS.Peak.Lattice

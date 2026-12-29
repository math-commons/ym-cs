import DiskTail
/-!
# Recovering the next coefficient from one positive real argument
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.ThinDisk
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
variable {p r n m K i : ℕ} {x y t s h d D B R C b ε : ℝ}

variable {f g : ℂ → ℂ}

lemma sample_frac (i : 0 ≤ h) (j : h ≤ 1/2) (n : ℕ) :
    h^n/(1-h) ≤ 2*h^n := by
  rw [div_le_iff₀ (by linarith : 0 < 1-h)]
  nlinarith only [mul_le_mul_of_nonneg_left j (pow_nonneg i n)]

lemma sample_first (a : Regular f) (i : 0 ≤ h) (j : h ≤ 1/2)
    (q : Small f n (h^(n+1))) : ‖f h‖ ≤ (n+2:ℝ)*h^n := by
  have v : h^(n+1) ≤ h^n := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (by positivity) (by linarith)
  refine (a.test q i (by linarith)).trans ?_
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left v (by positivity)) (sample_frac i j _)

theorem sample_next (a : Regular f) (c : Regular g) (i : 0 < h) (j : h ≤ 1/2)
    (q : Small f n (h^(n+1))) (v : Small g n (h^(n+1)))
    (lo : 1 ≤ s) (hi : s ≤ 2) (z : ‖g h‖ ≤ ‖f h‖ ^ s) :
    ‖series g n‖ ≤ (n+2:ℝ)^2 * (h^n)^(s-1) + (n+2:ℝ)*h := by
  have u := Real.rpow_le_rpow (norm_nonneg _) (sample_first a i.le j q) (by linarith : 0 ≤ s)
  rw [Real.mul_rpow (by positivity) (by positivity),
    show (h^n)^s = h^n*(h^n)^(s-1) from by
      calc
        _ = (h^n)^(1+(s-1)) := by ring_nf
        _ = _ := by rw [Real.rpow_add (by positivity),Real.rpow_one]] at u
  have k : (n+2:ℝ)^s ≤ (n+2:ℝ)^2 :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith : (1:ℝ) ≤ n+2) hi).trans_eq
      (by norm_cast)
  have j₁ := z.trans (u.trans (mul_le_mul_of_nonneg_right k (by positivity)))
  apply le_of_mul_le_mul_left _ (pow_pos i n)
  refine (c.next v i.le (by linarith)).trans ?_
  refine (add_le_add (add_le_add j₁ le_rfl) (sample_frac i.le j (n+1))).trans_eq ?_
  ring

#print axioms sample_frac
#print axioms sample_first
#print axioms sample_next

end YMCS.Marked.FiniteLevel.ThinDisk

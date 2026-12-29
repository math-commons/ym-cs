import PlateauDifference
import PlateauFifth
/-!
# A nonnegative spectral formula for every even difference of the trace
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.Plateau
open Torus Torus.ObservationGrid Five Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
variable {r n m k K i j : ℕ} {x y t s h d D B R C b ε δ z u v : ℝ}
variable {F : Box} {f g : ℝ → ℝ} {X : ℕ → ℝ}
def high (t h : ℝ) (k : ℕ) (x : ℝ) := x^t * ((x^h-1)^2)^k

lemma jump_sum (w : HeatList f X) (q : 0 < h) (p : 0 < t) (n : ℕ) :
    HasSum (fun j => X j ^ t * (X j ^ h-1)^n)
      (jump h (fun s => exp (f s)) n t) := by
  induction n generalizing t with
  | zero => simpa [jump] using w.2.2 t p
  | succ n ih =>
    rw [jump]
    have eq : (fun i => X i ^ t * (X i ^ h-1)^(n+1)) =
        fun i => X i ^ (t+h) * (X i ^ h - 1)^n - X i ^ t * (X i ^ h - 1)^n := by
      funext i
      rw [pow_succ,Real.rpow_add_of_nonneg (w.1 _) p.le q.le]
      ring
    rw [eq]
    exact (ih (add_pos p q)).sub (ih p)

lemma high_sum (w : HeatList f X) (q : 0 < h) (p : 0 < t) (k : ℕ) :
    HasSum (fun j => high t h k (X j)) (jump h (fun s => exp (f s)) (2*k) t) := by
  simpa only [high,pow_mul] using jump_sum w q p (2*k)

lemma high_nn (p : 0 ≤ x) (t h : ℝ) (k : ℕ) : 0 ≤ high t h k x := by
  unfold high
  positivity

lemma Flat.envelope (a : Flat f d B δ) (w : HeatList f X) (l : 3 ≤ B)
    (v : δ ≤ 1/128) (m : 1 ≤ t) (u : t ≤ 2*B) (i : ℕ) :
    X i ^ t ≤ 32 * X i := by
  have p := w.1 i
  rcases le_total (X i) 1 with c|c
  · have j := Real.rpow_le_rpow_of_exponent_ge_of_imp p c m (by intro _ e;linarith)
    rw [rpow_one] at j
    linarith only [j,p]
  let h := (B-1)/2
  have y := a.cluster w (show 0 < h by unfold h; linarith) (by unfold h; linarith)
    (by linarith : 1/2 ≤ X i)
  have g : X i ^ h ≤ 2 := by nlinarith
  have e := Real.rpow_le_rpow_of_exponent_le c (show t ≤ 1+h*5 by unfold h; linarith)
  rw [Real.rpow_add_of_nonneg p one_pos.le (by unfold h; linarith),rpow_one,Real.rpow_mul p] at e
  have z : (X i ^ h) ^ (5:ℝ) = (X i ^ h)^5 := by norm_cast
  rw [z] at e
  refine e.trans ?_
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_right _ p
  exact (pow_le_pow_left₀ (Real.rpow_nonneg p h) g 5).trans (by norm_num)

#print axioms jump_sum
#print axioms high_sum
#print axioms high_nn
#print axioms Flat.envelope
end YMCS.Marked.FiniteLevel.Plateau

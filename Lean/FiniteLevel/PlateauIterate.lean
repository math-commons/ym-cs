import PlateauAdvance
/-!
# Separate the number of time doublings from the outer width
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
lemma earlier (e : 0 ≤ δ) (a : factor^(n+1)*δ ≤ 1) : factor^n*δ ≤ 1 := by
  rw [pow_succ',mul_assoc] at a
  have p := factor_pos
  exact (le_mul_of_one_le_left (by positivity) factor_ge).trans a

theorem Patch.iterate (a : Patch F d B δ K) (w : Trace F) (l : 3 ≤ B)
    (e : 0 ≤ δ) (j : 0 < K) (q : factor^n*δ ≤ 1) :
    Patch (zoom F n) d B (factor^n*δ) (2^n*K) := by
  have p := factor_pos
  induction n with
  | zero => simpa [zoom_zero] using a
  | succ n ih =>
    have z := ih (earlier e q)
    rw [zoom_succ,pow_succ',mul_assoc,pow_succ',mul_assoc]
    exact z.advance (trace_zoom w n) l (by positivity)
      (by rwa [pow_succ',mul_assoc] at q) (by positivity)

theorem Patch.grow (a : Patch F d B δ K) (w : Trace F) (l : 3 ≤ B)
    (e : 0 ≤ δ) (j : 0 < K) (q : factor^m*δ ≤ 1) :
    Patch F d (2^m*B) (factor^m*δ) K := by
  have p := factor_pos
  induction m with
  | zero => simpa using a
  | succ m ih =>
    have z := ih (earlier e q)
    have h := l.trans (le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=m)))
    rw [pow_succ',mul_assoc,pow_succ',mul_assoc]
    exact z.expand w h (by positivity) (by rwa [pow_succ',mul_assoc] at q) j

theorem Patch.finish (a : Patch F d B δ 1) (w : Trace F) (l : 3 ≤ B)
    (e : 0 ≤ δ) (q : factor^(m+n)*δ ≤ 1) :
    Patch (zoom F n) d (2^m*B) (factor^(m+n)*δ) (2^n) := by
  have p := factor_pos
  have v : factor^n*δ ≤ 1 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ factor_ge (Nat.le_add_left n m)) e).trans q
  have z := a.iterate w l e one_pos v
  rw [mul_one] at z
  rw [pow_add,mul_assoc] at q ⊢
  exact z.grow (trace_zoom w n) l (by positivity) (by positivity) q

#print axioms earlier
#print axioms Patch.iterate
#print axioms Patch.grow
#print axioms Patch.finish
end YMCS.Marked.FiniteLevel.Plateau

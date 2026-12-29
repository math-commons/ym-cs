import WardScale
/-!
# Hankel minor interpolation on long axial segments, including zero entries
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Curvature

structure Axial (d : ℕ → ℝ) (N : ℕ) (B : ℝ) : Prop where
  nn : ∀ i, i ≤ N → 0 ≤ d i
  bound : ∀ i, i ≤ N → d i ≤ B
  minor : ∀ i j, i + j + j ≤ N → d (i+j)^2 ≤ d i * d (i+j+j)

namespace Axial
variable {d : ℕ → ℝ} {N s h k : ℕ} {B : ℝ} (a : Axial d N B)
include a

lemma rise (p : s+h+h ≤ N) (q : 2*d s < d (s+h)) : 2*d (s+h) < d (s+h+h) := by
  have x := a.nn s (by omega)
  have y := a.minor s h p
  have z : 0 < d (s+h) := by linarith
  by_contra! c
  nlinarith only [y,mul_le_mul_of_nonneg_left c x,mul_lt_mul_of_pos_right q z]

lemma growth (p : s+h+k*h ≤ N) (q : 2*d s < d (s+h)) :
    2^k * d (s+h) ≤ d (s+h+k*h) ∧ 2*d (s+k*h) < d (s+h+k*h) := by
  induction k with
  | zero => simpa using q
  | succ k ih =>
    rw [Nat.succ_mul] at p ⊢
    obtain ⟨w,e⟩ := ih (by omega)
    have t : 2 * d (s+h+k*h) < d (s+h+k*h+h) := by
      rw [show s+h+k*h = s+k*h+h by omega] at e ⊢
      apply a.rise (by omega) e
    rw [← Nat.add_assoc, show s+(k*h+h) = s+h+k*h by omega, pow_succ]
    exact ⟨by linarith only [w,t],t⟩

theorem interpolate (p : s+h+k*h ≤ N) :
    d (s+h) ≤ 2*d s + B / 2^k := by
  have r := a.nn s (by omega)
  have b := r.trans (a.bound s (by omega))
  rcases le_or_gt (d (s+h)) (2*d s) with q | q
  · exact q.trans (le_add_of_nonneg_right (by positivity))
  have u := (a.growth p q).1.trans (a.bound _ p)
  have v : d (s+h) ≤ B / 2^k := (le_div_iff₀ (show (0:ℝ) < 2^k by positivity)).mpr
    (by rw [mul_comm]; exact u)
  exact v.trans (le_add_of_nonneg_left (by positivity))

end Axial

#print axioms Axial.rise
#print axioms Axial.growth
#print axioms Axial.interpolate

end YMCS.Curvature

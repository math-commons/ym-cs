import SpanSize
/-!
# Uniform bounds for the interpolation count and the cost of one division
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.ThinDisk.Bridge
open Torus Torus.ObservationGrid Five Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
variable {p r n m K i j L l : ℕ} {x y t s h d D B R C b ε z : ℝ}
variable {F : Box} {f g : ℝ → ℝ} {X w : ℕ → ℝ}

lemma samples (a : 4 ≤ R) (d : 0 ≤ D) (h : D+1 ≤ x) :
    (Arc.count R D:ℝ)+1 ≤ 4*R*x := by
  have b : 0 ≤ R := by linarith
  have v := (Nat.ceil_lt_add_one
    (show 0 ≤ 2*R*(D+1) by positivity)).le
  rw [Arc.count]
  nlinarith only [v,a,mul_nonneg b d,mul_le_mul_of_nonneg_left h b]

lemma log_high (p : 1 ≤ x) (a : 0 < y) (b : y ≤ 2^176*x^23) :
    log y ≤ 256 * height x := by
  refine (log_le_log a b).trans ?_
  have e := one_pos.trans_le p
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow]
  push_cast
  unfold height
  linarith only [Real.log_le_sub_one_of_pos (two_pos : (0:ℝ) < 2),log_nonneg p]

lemma step_log (p : 1 ≤ y) (a : 4 ≤ R) (g : R ≤ 2^24*y^3)
    (d : 0 ≤ D) (h : D+1 ≤ x) (v : x ≤ 2^100*y^14) :
    log (2/Arc.delta R D) ≤ 256 * height y := by
  have q : 0 < R := by linarith
  have u := one_pos.trans_le (Arc.count_one a d)
  have e := one_pos.trans_le p
  have w : 0 < x := by linarith only [h,d]
  have z : 2 / Arc.delta R D = 4 * R^2 * (Arc.count R D:ℝ) := by
    unfold Arc.delta Arc.span
    field_simp
    ring
  rw [z]
  refine log_high p (by positivity) ?_
  have m : (Arc.count R D:ℝ) ≤ 4*R*x := by linarith only [samples a d h]
  calc
    _ ≤ 4 * (2^24*y^3)^2 * (4*(2^24*y^3)*(2^100*y^14)) := by
      refine mul_le_mul (by gcongr) (m.trans ?_) u.le (by positivity)
      gcongr
    _ = 2^176*y^23 := by ring

#print axioms samples
#print axioms log_high
#print axioms step_log
end YMCS.Marked.FiniteLevel.ThinDisk.Bridge

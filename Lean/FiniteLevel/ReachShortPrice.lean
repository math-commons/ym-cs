import ReachGate
/-!
# Only logarithmic rank dependence for the fixed-distance continuation
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.ThinDisk.Recenter
open Torus Torus.ObservationGrid Five Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
variable {p r n m K i j L l : ℕ} {x y t s h d D B R C b ε z : ℝ}
variable {F : Box} {f g : ℝ → ℝ} {X w : ℕ → ℝ}

variable {S : ℝ}
open Arc Bridge

lemma compare (a : 4 ≤ R) (i : R ≤ S) (d : 0 ≤ D) :
    log (2/spacing R S D) ≤ log (2/delta S D) := by
  have p := (step_bounds a i d).1
  have q := (delta_bounds (a.trans i) d).1
  have z := one_pos.trans_le (count_one a d)
  have w : Arc.count R D ≤ Arc.count S D := by
    unfold Arc.count
    exact Nat.ceil_mono (by gcongr)
  apply Real.log_le_log (by positivity)
  apply div_le_div_of_nonneg_left (by norm_num) q
  exact div_le_div_of_nonneg_left (span_pos (a.trans i)).le z (Nat.cast_le.mpr w)

lemma pay_short (p : 1 ≤ y) (d : 0 ≤ D) (h : D+1 ≤ x) (v : x ≤ 2^100*y^14) :
    fare 16 (16*y) D + 1 ≤ 2^15 * height y * x := by
  have k := height_ge p
  have b := one_pos.trans_le k
  have u : 0 < x := by linarith only [d,h]
  have a : (4:ℝ) ≤ 16 := by norm_num
  have i : 16 ≤ 16*y := by linarith
  have g : 16*y ≤ 2^24*y^3 := by linarith only [le_self_pow₀ p (by decide : 3 ≠ 0),p]
  have w := samples a d h
  have z := mul_le_mul_of_nonneg_left ((compare a i d).trans (step_log p (a.trans i) g d h v))
    (show 0 ≤ (Arc.count 16 D:ℝ)+1 by positivity)
  have c := z.trans (mul_le_mul_of_nonneg_right w (by positivity))
  have s := le_mul_of_one_le_left u.le k
  unfold fare
  linarith only [h,s,c,u]

#print axioms compare
#print axioms pay_short
end YMCS.Marked.FiniteLevel.ThinDisk.Recenter

import SpanRatios
/-!
# Absorbing the three successive volume comparisons below the signed threshold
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
open Arc FiveBox FiveBox.CapSignal

lemma long (r : ℕ) : 128*(r+1)^2 ≤ Corner.aspect r := by
  have a : 0 < widthAt r := by unfold widthAt; omega
  have q := (Corner.sized r).large
  rw [mul_pow] at q
  exact ((Nat.mul_le_mul_right _ (show 128 ≤ (128:ℕ)^2 by decide)).trans q).trans
    (Nat.le_mul_of_pos_left _ a)

lemma dominates (r : ℕ) : r ≤ Corner.aspect r := by
  apply le_trans _ (long r)
  nlinarith [Nat.zero_le r]

lemma ceiling_nn (u : 0 < r) : 0 ≤ ceiling r := by
  apply log_nonneg
  have z : (1:ℝ) ≤ r := by exact_mod_cast u
  linarith

theorem slack (o : 0 < r) (v : 128*(r+1)^2 ≤ L) :
    exp (ceiling r + 2*ceiling r / L) ≤ r+1/16 := by
  have p : 0 < L := lt_of_lt_of_le (by positivity) v
  have g : 128*((r:ℝ)+1)^2 ≤ L := by exact_mod_cast v
  have z := ceiling_nn o
  have w : ceiling r ≤ (r:ℝ)+1 := by
    unfold ceiling
    linarith only [Real.log_le_sub_one_of_pos (show 0 < (r:ℝ)+1/64 by positivity)]
  have e : 0 ≤ 2*ceiling r / L := by positivity
  have b : ((r:ℝ)+1)*(2*ceiling r / L) ≤ 1/64 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith only [g,mul_le_mul_of_nonneg_left w (show 0 ≤ (r:ℝ)+1 by positivity)]
  have q := Five.exp_estimate e (by nlinarith only [b,e,mul_nonneg (Nat.cast_nonneg (α:=ℝ) r) e])
  have d : exp (ceiling r) = (r:ℝ)+1/64 := exp_log (by positivity)
  rw [exp_add,d]
  nlinarith only [mul_le_mul_of_nonneg_left q (show 0 ≤ (r:ℝ)+1/64 by positivity),e,b]

#print axioms long
#print axioms dominates
#print axioms slack
end YMCS.Marked.FiniteLevel.ThinDisk.Bridge

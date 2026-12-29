import LateralDepth

/-!
# Uniform pressure residual on every sufficiently large integer cube
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Counts
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
open YMCS.Marked
open Slab.AlongTime
open Slab.AlongTime.Lattice (density_bounds)
open Stress (TwoStep leafLog bareList bare_valid unitWeight normalize_sum)
variable {β ε α B C L R η μ z M : ℝ} {k : ℤ} {l d : ℕ}
variable {n j m t s x y a b c i r h K : ℕ}
variable {X D Y : ℕ → ℝ} {P : Period → ℝ} {q : Mesh 1}
variable {G : ℕ → ℕ → ℝ}

variable {v w : ℕ}

open Pressure (latticePressure fixed_lattice perSite perSite_laws two_pos_nat)

def excessAt (β : ℝ) (k : ℤ) (t x y : ℕ) :=
  leafLog β k t x y - latticePressure β k * ((t:ℝ)*x*y)

def slope (β : ℝ) (k : ℤ) (x y : ℕ) :=
  log (bareList k β x y 0) - latticePressure β k * (x:ℝ)*y

lemma excess_rotate (β : ℝ) (k : ℤ) (t x y : ℕ) :
    excessAt β k t x y = excessAt β k x y t := by
  rw [excessAt,excessAt,log_cycle β k t]
  ring

lemma excess_line (β : ℝ) (k : ℤ) (t x y : ℕ) :
    excessAt β k t x y = (t:ℝ)*slope β k x y + Lattice.error β k t x y := by
  unfold excessAt slope Lattice.error Slab.AlongTime.residual
  ring

lemma excess_nonneg (p : 0 ≤ β) (k : ℤ) (a : 2 ≤ t) (b : 2 ≤ x) (c : 2 ≤ y) :
    0 ≤ excessAt β k t x y := by
  have e := (fixed_lattice p k).2 t x y a b c
  exact sub_nonneg.mpr ((le_div_iff₀ (mul_pos (mul_pos (two_pos_nat a) (two_pos_nat b))
    (two_pos_nat c))).mp e)

lemma Ready.pressure_ge (h : Ready β k r n M) (a : n ≤ t) :
    lowPressure β k r t ≤ latticePressure β k := by
  have f (i : ℕ) : lowPressure β k r t ≤ lowPressure β k r (2^i*t) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ',mul_assoc]
      exact ih.trans (h.twice (a.trans (Nat.le_mul_of_pos_left _ (by positivity))))
  apply ge_of_tendsto (fixed_lattice h.nn k).1
  filter_upwards [eventually_ge_atTop 2] with j e
  have w := h.floor.trans a
  have v := (Nat.lt_two_pow_self (n:=j)).le.trans
    (Nat.le_mul_of_pos_right _ (show 0 < t by omega))
  exact ((f j).trans (lowPressure_le _ _ _ _)).trans
    ((perSite_laws h.nn k).down e e e v v v)

lemma Ready.cube_cost (h : Ready β k r n M) (a : n ≤ t) :
    excessAt β k t t t ≤ 2*log (r+1:ℝ) := by
  have d := (div_le_iff₀ (pow_pos (two_pos_nat (h.floor.trans a)) 3)).mp (h.pressure_ge a)
  rw [excessAt,show (t:ℝ)*t*t = t^3 by ring]
  linarith

#print axioms excess_rotate
#print axioms excess_line
#print axioms excess_nonneg
#print axioms Ready.pressure_ge
#print axioms Ready.cube_cost

end YMCS.Five.Exterior.Counts

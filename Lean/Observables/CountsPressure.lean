import CountsOrdinary

/-!
# A uniform order-one pressure remainder on the starting cube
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

open Pressure (perSite two_pos_nat perSite_laws)

def lowPressure (β : ℝ) (k : ℤ) (r t : ℕ) :=
  (leafLog β k t t t - 2*log (r+1:ℝ))/(t:ℝ)^3

lemma Ready.twice (h : Ready β k r n M) (a : n ≤ t) :
    lowPressure β k r t ≤ lowPressure β k r (2*t) := by
  have i : t ∈ Set.Icc n (2*t) := ⟨a,by omega⟩
  have j : 2*t ∈ Set.Icc n (2*t) := ⟨by omega,le_rfl⟩
  have b := h.square a i i
  have c := h.square a i j
  have d := h.square a j j
  unfold Lattice.cost at b c d
  rw [log_cycle β k (2*t) t t] at b
  rw [log_cycle β k (2*t) t (2*t)] at c
  have v := two_pos_nat (h.floor.trans a)
  unfold lowPressure
  push_cast
  field_simp
  linarith only [b,c,d]

lemma Ready.dyadic (h : Ready β k r n M) (j : ℕ) :
    lowPressure β k r n ≤ lowPressure β k r (2^j*n) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',mul_assoc]
    exact ih.trans (h.twice (Nat.le_mul_of_pos_left n (by positivity)))

lemma lowPressure_le (β : ℝ) (k : ℤ) (r t : ℕ) :
    lowPressure β k r t ≤ perSite β k t t t := by
  rw [lowPressure,perSite,show (t:ℝ)*t*t = t^3 by ring]
  exact div_le_div_of_nonneg_right (sub_le_self _ (mul_nonneg (by norm_num)
    (log_nonneg (by simp)))) (by positivity)

theorem Ready.pressure (h : Ready β k r n M) (a : n ≤ t) (b : n ≤ x) (c : n ≤ y) :
    lowPressure β k r n ≤ perSite β k t x y := by
  let j := max t (max x y)
  have u := h.floor
  have v := (Nat.lt_two_pow_self (n:=j)).le.trans
    (Nat.le_mul_of_pos_right _ (show 0 < n by omega))
  exact ((h.dyadic j).trans (lowPressure_le _ _ _ _)).trans
    ((perSite_laws h.nn k).down (u.trans a) (u.trans b) (u.trans c)
      ((le_max_left _ _).trans v) (((le_max_left _ _).trans (le_max_right _ _)).trans v)
      (((le_max_right _ _).trans (le_max_right _ _)).trans v))

#print axioms Ready.twice
#print axioms Ready.dyadic
#print axioms lowPressure_le
#print axioms Ready.pressure

end YMCS.Five.Exterior.Counts

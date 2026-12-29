import WidePower
/-!
# Rebasing the shifted trace leaves the half-cut identity exact
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.WindowTest
open Torus Torus.ObservationGrid Five Five.Exterior Five.Exterior.Slab InfiniteBox
open FiveBox
open Torus.ShortTrace (Padded)
variable {B : Schedule} {l j t x y a b c i s n m r Q d : ℕ}
variable {U : Modes} {F : Logs} {p q u v ε : ℝ}
variable {L : ℕ} {C z : ℝ} {w Z : ℕ → ℝ}


def shift (B : Schedule) (l j : ℕ) (p : ℝ) (U : Modes) (t x y : ℕ) :=
  value (B.logs l j) p (t,x,y) - 2*portion (U x y) (weights B l j p x y) t

lemma multiplier (F : Logs) (p : ℝ) (a : t*x = n*b) (y : ℕ) :
    change F p x y ^ t = change F p b y ^ n := by
  have f : (t:ℝ)*x=n*(b:ℝ) := by exact_mod_cast a
  unfold change
  rw [← exp_nat_mul,← exp_nat_mul]
  congr 1
  linear_combination (FiveBox.bulk F-p)*y*f

lemma scale_shift (B : Schedule) (l j : ℕ) (p : ℝ) (U : Modes) (t x y : ℕ) :
    shift B l j p U t x y = change (B.logs l j) p x y ^ t * B.shift l j U t x y := by
  have e : portion (U x y) (weights B l j p x y) t =
      change (B.logs l j) p x y ^ t * B.oddSum l j U t x y := by
    rw [Schedule.oddSum,portion,portion,← tsum_mul_left]
    refine tsum_congr fun i => ?_
    by_cases z : i ∈ U x y
    · rw [Set.indicator_of_mem z,Set.indicator_of_mem z,weights,mul_pow]
    · rw [Set.indicator_of_notMem z,Set.indicator_of_notMem z,mul_zero]
  rw [shift,reprime,e,Schedule.shift]
  ring

theorem exchange (d : B.Exchange l j U) (p : ℝ) (u : 0 < n) (v : 0 < y) :
    shift B l j p U 1 (2*n) y = shift B l j p U n 2 y := by
  rw [scale_shift,scale_shift,d _ _ u v,multiplier _ p (by ring : 1*(2*n)=n*2)]

def Light (B : Schedule) (l j : ℕ) (p : ℝ) (U : Modes) (x y : ℕ) :=
  ∀ i ∈ U x y, weights B l j p x y i ≤ 1/2

lemma small (h : Grid (B.logs l j) p C r)
    (u : 0 < x) (v : 0 < y) (a : x ≤ spanAt r) (b : y ≤ spanAt r)
    (g : Light B l j p U x y) (k : 0 < n) :
    portion (U x y) (weights B l j p x y) n ≤ 16*FiveBox.tiny := by
  have f := subset_small (line p B l j x y) (h.start u v a b) g
  exact (portion_power (line p B l j x y) (U x y) k).trans
    ((pow_le_pow_left₀ (tsum_nonneg (Set.indicator_nonneg
      (fun i _ => (line p B l j x y).1 i))) f n).trans
      (pow_le_of_le_one (by unfold FiveBox.tiny; norm_num) (by unfold FiveBox.tiny; norm_num) k.ne'))

#print axioms exchange
#print axioms small

end YMCS.Marked.FiniteLevel.WindowTest

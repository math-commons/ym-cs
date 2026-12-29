import WilsonPowers
/-!
# Cooling for Wilson tails and for a time-independent selection of eigenvalues
The selection represents the minus subspace of a commuting half-translation.
No simultaneous choice of the two half-period eigenbases is required.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox

lemma sum_power {z : ℕ → ℝ} (a : Summable z) (n : ∀ i, 0 ≤ z i)
    {m : ℕ} (p : 0 < m) : ∑' i, z i ^ m ≤ (∑' i, z i)^m := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  have v (i : ℕ) : z i ^ (d+1) ≤ z i * (∑' i, z i)^d := by
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (n i) (a.le_tsum i fun j _ => n j) _) (n i)
  have e := a.mul_right ((∑' i, z i)^d)
  have h := Summable.of_nonneg_of_le (fun i => pow_nonneg (n i) _) v e
  exact (h.tsum_le_tsum v e).trans_eq (by rw [tsum_mul_right,pow_succ'])

/-- Each ordered spatial pair has a choice of odd eigenmodes.
The first coordinate denotes the translated axis. -/
abbrev Modes := ℕ → ℕ → Set ℕ

def Cools (f : Rate) :=
  ∀ t x y m : ℕ, 0 < t → 0 < x → 0 < y → 0 < m → f (m*t) x y ≤ (f t x y)^m

namespace Schedule
variable (B : Schedule) (l j r : ℕ) (U : Modes)

def oddAt : Rate := fun t x y =>
  ∑' i, (U x y).indicator (B.weights l j t x y) i

lemma tail_nn (t x y : ℕ) : 0 ≤ B.tailAt l j r t x y :=
  tsum_nonneg fun _ => pow_nonneg
    (div_nonneg ((B.genuine l j x y).1 _) (B.genuine l j x y).top.le) _

lemma odd_nn (t x y : ℕ) : 0 ≤ B.oddAt l j U t x y :=
  tsum_nonneg fun _ => Set.indicator_nonneg (fun _ _ => pow_nonneg
    (div_nonneg ((B.genuine l j x y).1 _) (B.genuine l j x y).top.le) _) _

theorem tail_cools : Cools (B.tailAt l j r) := by
  intro t x y m pt _ _ pm
  have w := B.unit l j pt x y
  have h := sum_power ((summable_nat_add_iff r).mpr w.sum) (fun i => w.nn (i+r)) pm
  simp_rw [B.weight_power] at h
  exact h

theorem odd_cools : Cools (B.oddAt l j U) := by
  intro t x y m pt _ _ pm
  have w := B.unit l j pt x y
  have e (i : ℕ) :
      (U x y).indicator (B.weights l j (m*t) x y) i =
        ((U x y).indicator (B.weights l j t x y) i)^m := by
    by_cases z : i ∈ U x y
    · rw [Set.indicator_of_mem z,Set.indicator_of_mem z,B.weight_power]
    · rw [Set.indicator_of_notMem z,Set.indicator_of_notMem z,zero_pow pm.ne']
  unfold oddAt
  simp_rw [e]
  exact sum_power (w.sum.indicator _) (Set.indicator_nonneg (fun i _ => w.nn i)) pm

/-- Maximise over both orientations. This avoids a tie-breaking hypothesis
when the ordered spectrum has multiplicities. -/
def rate : Rate := fun t x y =>
  max (max (B.tailAt l j r t x y) (B.oddAt l j U t x y))
      (max (B.tailAt l j r t y x) (B.oddAt l j U t y x))

theorem rules (h : OneSide r (B.rate l j r U)) : Rules r (B.rate l j r U) := by
  refine ⟨fun t x y => (B.tail_nn l j r t x y).trans
    ((le_max_left _ _).trans (le_max_left _ _)),fun _ _ _ => max_comm _ _,?_,h⟩
  intro t x y m pt px py pm
  have a := B.tail_cools l j r t x y m pt px py pm
  have b := B.odd_cools l j U t x y m pt px py pm
  have c := B.tail_cools l j r t y x m pt py px pm
  have d := B.odd_cools l j U t y x m pt py px pm
  refine max_le (max_le (a.trans ?_) (b.trans ?_)) (max_le (c.trans ?_) (d.trans ?_))
  · exact pow_le_pow_left₀ (B.tail_nn ..) ((le_max_left _ _).trans (le_max_left _ _)) m
  · exact pow_le_pow_left₀ (B.odd_nn ..) ((le_max_right _ _).trans (le_max_left _ _)) m
  · exact pow_le_pow_left₀ (B.tail_nn ..) ((le_max_left _ _).trans (le_max_right _ _)) m
  · exact pow_le_pow_left₀ (B.odd_nn ..) ((le_max_right _ _).trans (le_max_right _ _)) m

end Schedule

#print axioms sum_power
#print axioms Schedule.tail_cools
#print axioms Schedule.odd_cools
#print axioms Schedule.rules

end FiveBox
end YMCS.Marked.FiniteLevel

import LadderBudget
/-!
# All omitted terms together and all odd terms together are affordable
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.Ladder
open Torus Torus.ObservationGrid Five Five.Exterior Five.Exterior.Slab InfiniteBox
open FiveBox FiveBox.CapSignal
variable {B : Schedule} {l j t x y a b c i s n m r Q d : ℕ}
variable {U : Modes} {F : Logs} {p q u v ε : ℝ}

variable {w : ℕ → ℝ}

lemma submass (g : Summable w) (m : ∀ i, 0 ≤ w i)
    (p : ∑' i, w i ≤ (r:ℝ)+1/2)
    (h : ∀ i, w i ≤ loss r) (a : 0 < Q) (d : (128*(r+1))^2 ≤ Q) :
    ∑' i, w i^Q ≤ bound r 0 := by
  have e (i : ℕ) : w i^Q ≤ w i * loss r ^ (Q-1) := by
    have z := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (m i) (h i) (Q-1)) (m i)
    rwa [← pow_succ',Nat.sub_add_cancel a] at z
  have z := g.mul_right (loss r ^ (Q-1))
  refine ((Summable.of_nonneg_of_le (fun i => pow_nonneg (m i) _) e z).tsum_le_tsum e z).trans ?_
  rw [tsum_mul_right]
  exact (mul_le_mul_of_nonneg_right p (pow_nonneg (loss_nn r) _)).trans (cooled d)

lemma omitted (p : Narrow (B.logs l j) r x y) (a : 0 < Q) (d : (128*(r+1))^2 ≤ Q) :
    B.tailAt l j r Q x y ≤ bound r 0 := by
  have g := B.unit l j one_pos x y
  have h : ∑' i, B.weights l j 1 x y (i+r) ≤ (r:ℝ)+1/2 := by
    have t := p.mass
    rw [Exterior.mass,← g.sum.sum_add_tsum_nat_add r] at t
    exact le_trans (le_add_of_nonneg_left (sum_nonneg fun i _ => g.nn i)) t
  have z := submass ((summable_nat_add_iff r).mpr g.sum) (fun i => g.nn (i+r)) h
    (fun i => after_rank g p.mass (Nat.le_add_left r i)) a d
  simpa only [Schedule.tailAt,B.weight_power,mul_one] using z

lemma odd_modes (p : Narrow (B.logs l j) r x y)
    (h : ∀ i ∈ U x y, B.weights l j 1 x y i ≤ 1/4)
    (a : 0 < Q) (d : (128*(r+1))^2 ≤ Q) :
    B.oddAt l j U Q x y ≤ bound r 0 := by
  have g := B.unit l j one_pos x y
  have z := g.sum.indicator (U x y)
  have t := Set.indicator_nonneg (fun i (_ : i ∈ U x y) => g.nn i)
  have y₁ : ∑' i, (U x y).indicator (B.weights l j 1 x y) i ≤ (r:ℝ)+1/2 :=
    (z.tsum_le_tsum (fun i => Set.indicator_le_self' (fun k _ => g.nn k) i) g.sum).trans p.mass
  have u : ∀ i, (U x y).indicator (B.weights l j 1 x y) i ≤ loss r := by
    intro i
    rw [Set.indicator_apply]
    split
    · exact (h i (by assumption)).trans (loss_ge r)
    exact loss_nn r
  have l := submass z t y₁ u a d
  simpa only [Schedule.oddAt,Set.indicator_apply,ite_pow,zero_pow a.ne',B.weight_power,mul_one] using l

#print axioms submass
#print axioms omitted
#print axioms odd_modes
end YMCS.Marked.FiniteLevel.Ladder

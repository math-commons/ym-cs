import LateralRestart

/-!
# Cool the discarded heat weights after restarting at the surviving rank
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
variable {β ε α A B C L R η μ z M : ℝ} {k : ℤ} {l d : ℕ}
variable {n j m t s x y a b c i r h K : ℕ}
variable {X D Y : ℕ → ℝ} {P : Period → ℝ} {q : Mesh 1}
variable {G : ℕ → ℕ → ℝ}

variable {v w : ℕ}

open Pressure (latticePressure fixed_lattice perSite perSite_laws two_pos_nat)

variable {J N : ℕ}

def discarded (β : ℝ) (k : ℤ) (d t x y : ℕ) :=
  ∑' i, weights (bareList k β x y) t (i+d)

def retained (β : ℝ) (k : ℤ) (d t x y : ℕ) :=
  ∑ i ∈ Finset.range d, weights (bareList k β x y) t i

lemma split_heat (p : 0 ≤ β) (a : 2 ≤ t) (k : ℤ) (d x y : ℕ) :
    retained β k d t x y + discarded β k d t x y = exp (Lattice.error β k t x y) := by
  have h := heat_sum p a k x y
  exact (h.summable.sum_add_tsum_nat_add d).trans h.tsum_eq

lemma retained_range (p : 0 ≤ β) (a : 2 ≤ t) (k : ℤ) (d x y : ℕ) :
    retained β k d t x y ∈ Set.Icc (0:ℝ) d := by
  have h := valid (bare_valid k x y p) a
  refine ⟨sum_nonneg fun _ _ => h.nn _,?_⟩
  calc
    _ ≤ ∑ _ ∈ Finset.range d, (1:ℝ) := sum_le_sum fun i _ =>
      (h.order (Nat.zero_le i)).trans_eq h.first
    _ = _ := by simp

lemma discarded_sum (p : 0 ≤ β) (a : 2 ≤ t) (k : ℤ) (d x y : ℕ) :
    HasSum (fun i => weights (bareList k β x y) t (i+d)) (discarded β k d t x y) := by
  have w : Summable (fun i => weights (bareList k β x y) t (i+d)) :=
    (heat_sum p a k x y).summable.comp_injective (i:=fun i => i+d)
      (fun _ _ v => Nat.add_right_cancel v)
  exact w.hasSum

theorem Ready.cool_tail (h : Ready β k d n M) (a : n ≤ t) (p : 2*t ≤ s)
    (b : n ≤ x) (c : n ≤ y) :
    discarded β k d s x y ≤ exp (-M*t) * exp (Lattice.error β k t x y) := by
  have w := h.floor.trans a
  have r := bare_valid k x y h.nn
  have u := discarded_sum h.nn w k d x y
  have v := discarded_sum h.nn (by omega : 2 ≤ s) k d x y
  refine le_trans (b:=exp (-M*t)*discarded β k d t x y) ?_ ?_
  · refine hasSum_le (fun i => ?_) v (u.mul_left _)
    have j := h.gap b c (Nat.le_add_left d i)
    have z : 0 ≤ unitWeight (bareList k β x y) (i+d) := div_nonneg (r.1 _) r.top.le
    unfold weights
    rw [show s = s-t+t by omega,pow_add,mul_comm (-M),exp_nat_mul]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg z _)
    exact (pow_le_pow_of_le_one z (j.trans (exp_le_one_iff.mpr (neg_nonpos.mpr h.rate.le)))
      (by omega : t ≤ s-t)).trans (pow_le_pow_left₀ z j t)
  rw [← split_heat h.nn w k d x y]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (retained_range h.nn w k d x y).1)
    (exp_pos _).le

#print axioms split_heat
#print axioms retained_range
#print axioms discarded_sum
#print axioms Ready.cool_tail

end YMCS.Five.Exterior.Counts

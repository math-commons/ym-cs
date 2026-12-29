import LadderSystem
/-!
# Restricting a cyclic translation to its dyadic subgroup preserves the parity labels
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
open Momentum Projection
variable {W : Shifts} {A : Sectors}

def pool (x Q : ℕ) (H : ℕ → ℝ) (s : ℕ) : ℝ :=
  ∑ i ∈ range x, if i % Q = s then H i else 0

lemma pool_sum (u : 0 < Q) (x : ℕ) (H : ℕ → ℝ) :
    ∑ s ∈ range Q, pool x Q H s = ∑ i ∈ range x, H i := by
  unfold pool
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by simp [Nat.mod_lt i u]

lemma pool_nn {H : ℕ → ℝ} (h : ∀ i, 0 ≤ H i) (x Q s : ℕ) :
    0 ≤ pool x Q H s := by
  apply sum_nonneg
  intro i _
  split <;> simp [h]

lemma pool_part {H : ℕ → ℝ} (h : ∀ i, 0 ≤ H i) (g : i < x) :
    H i ≤ pool x Q H (i%Q) := by
  unfold pool
  have v (b : ℕ) (_ : b ∈ range x) :
      0 ≤ if b % Q = i % Q then H b else 0 := by split <;> simp [h]
  simpa only [if_true] using single_le_sum v (mem_range.mpr g)

lemma pool_parity (e : Even Q) (o : Odd i) : Odd (i%Q) := by
  rw [Nat.odd_iff,Nat.mod_mod_of_dvd i (even_iff_two_dvd.mp e)]
  exact Nat.odd_iff.mp o

lemma angle_reduce (u : 0 < Q) (v : 0 < a) (i : ℕ) (m : ℤ) :
    angle Q ((i%Q:ℕ)*m) = angle (a*Q) (i*((a:ℤ)*m)) := by
  have y : ((i:ℤ)*m) = (i%Q:ℕ)*m + Q*((i/Q:ℕ)*m) := by
    have h : ((i%Q:ℕ):ℤ) + Q*((i/Q:ℕ):ℤ) = i := by exact_mod_cast Nat.mod_add_div i Q
    linear_combination -m*h
  rw [show (i:ℤ)*(a*m) = a*(i*m) by ring,Momentum.scale v,y,Momentum.add,
    (Momentum.primitive u _).mpr (dvd_mul_right _ _),mul_one]

#print axioms pool_sum
#print axioms pool_part
#print axioms pool_parity
#print axioms angle_reduce
end YMCS.Marked.FiniteLevel.Ladder

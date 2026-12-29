import LadderResidues
/-!
# The Fourier sum on each subgroup is the actual shifted trace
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

lemma folded (h : Q*1 ∣ 2^n) (v : 0 < a) (H : Fin (a*Q) → ℕ → ℝ) (m : ℤ) :
    Projection.trace (Momentum.canonical h) (pool (a*Q) Q (extend H 1)) m =
      wave H 1 ((a:ℤ)*m) := by
  have u : 0 < Q := Nat.pos_of_dvd_of_pos (by simpa using h : Q ∣ 2^n) (by positivity)
  rw [← wave_eq]
  simp only [Projection.trace,Momentum.canonical,Nat.mul_one,pool,Complex.ofReal_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single_of_mem (i%Q) (mem_range.mpr (Nat.mod_lt _ u))]
  · rw [if_pos rfl,angle_reduce u v]
  intro s _ g
  rw [if_neg (Ne.symm g),Complex.ofReal_zero,zero_mul]

variable (S : System B l j)

def source (x y : ℕ) := extend (S.sectors x y) 1

def bins (a Q y : ℕ) := pool (a*Q) Q (source S (a*Q) y)

lemma System.bin_total (e : Even Q) (u : 0 < Q) (v : 0 < a) (g : 0 < y) :
    ∑ s ∈ range Q, bins S a Q y s = primed (B.logs l j) (1,a*Q,y) := by
  rw [bins,pool_sum u]
  exact S.law.extend_sum one_pos (by positivity) g (e.mul_left a)

theorem System.bin_odd (e : Even Q) (u : 0 < Q) (v : 0 < a) (g : 0 < y)
    (z : i ∈ S.modes (a*Q) y) :
    ∃ s, s < Q ∧ Odd s ∧ B.scaledWeights l j (a*Q) y i ≤ bins S a Q y s := by
  have p : 0 < a*Q := by positivity
  obtain ⟨s,w,o,h⟩ := S.label.odd p g (e.mul_left a) i z
  exact ⟨s%Q,Nat.mod_lt _ u,pool_parity e o,
    h.trans (pool_part (S.label.nn one_pos p g (e.mul_left a)) w)⟩

#print axioms folded
#print axioms System.bin_total
#print axioms System.bin_odd
end YMCS.Marked.FiniteLevel.Ladder

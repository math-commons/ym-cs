import LoopTimeEdge
/-!
# Moving the reflection site into the empty interval before the spectator histories
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

lemma front_shift_put (i : ℕ) {d : ℤ} {w : Tape ℤ} (a : 0 ≤ d)
    (b : d+d < ((N 2).val:ℤ)) (p : Front N (move d w)) : Front N (move d (put i w)) := by
  intro x u
  simp only [move,put,retime_cons,zero_add,List.mem_cons] at u
  rcases u with rfl|h
  · exact ⟨a,b⟩
  exact p _ h

def Buffer (N : Shape) (w : Tape ℤ) (n : ℕ) : Prop :=
  1 ≤ n ∧ 4*(n:ℤ) < ((N 2).val:ℤ) ∧ Room N w ((n:ℤ)+n)

variable {w : Tape ℤ} {n : ℕ}

lemma Buffer.front (p : Buffer N w n) : Front N w := by
  simpa only [move_zero] using p.2.2 0 (by simp)

lemma Buffer.shifted (p : Buffer N w n) (i : ℕ) {r : ℤ} (u : 0 ≤ r) (v : r ≤ (n:ℤ)+n) :
    Front N (move r (put i w)) := by
  have h := p.2.1
  exact front_shift_put _ u (by omega) (p.2.2 _ (by rw [abs_of_nonneg u]; exact v))

lemma Buffer.left (p : Buffer N w n) (i : ℕ) :
    Room N (move n (put i (put i w))) n := by
  intro d h
  rw [abs_le] at h
  have y := p.2.1
  rw [move_move]
  exact front_shift_put _ (by omega) (by omega) (p.shifted _ (by omega) (by omega))

lemma Buffer.right (p : Buffer N w n) : Room N (move (-(n:ℤ)) w) n := by
  intro d h
  rw [abs_le] at h
  rw [move_move]
  exact p.2.2 _ (abs_le.mpr (by omega))

variable {β : ℝ} (l : ℕ) (C : ℕ → Spatial N)

lemma recut (a : EvenBox N) (b : 1 ≤ β) (i : ℕ) (p : Buffer N w n) :
    (n:ℝ) * ‖pair β l C (put i (put i w)) (move 1 w) -
      pair β l C (put i (put i w)) w‖ ≤ 2 := by
  have k := jitter l C a b (p.left i) p.right p.1
    (show (n:ℤ) * |(1:ℤ)| ≤ n by simp)
  rw [move_move,pair_move,pair_move,← add_assoc,add_neg_cancel,zero_add,move_zero] at k
  exact k

theorem one_tick (a : EvenBox N) (b : 1 ≤ β) (i : ℕ) (p : Buffer N w n) :
    (n:ℝ) * (echo β l C (put i w) 0 - echo β l C (put i w) 1) ≤
      2 + n * (stepIncrement β l C i w).re / 2 := by
  have u := recut l C a b i p
  rw [norm_sub_rev] at u
  have z := (mul_le_mul_of_nonneg_left (Complex.re_le_norm _)
    (by positivity : 0 ≤ (n:ℝ))).trans u
  rw [Complex.sub_re,at_zero_pair] at z
  rw [step_identity _ _ _ a b i p.front]
  have h : echo β l C (put i w) 0 = (pair β l C (put i w) (put i w)).re := by
    rw [echo,move_zero]
  rw [h]
  linarith only [z]

#print axioms front_shift_put
#print axioms Buffer.front
#print axioms Buffer.shifted
#print axioms Buffer.left
#print axioms Buffer.right
#print axioms recut
#print axioms one_tick

end YMCS.Torus.WilsonLoop.Time

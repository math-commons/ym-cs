import CloverShellOpLine
/-! Build the occupied stack recursively from arbitrary ordered positions with at least eight lattice sites between successive centers. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Bridge.Chart
namespace Unpaired
variable {ι : Type*} {F : Filter ι} {o : ι → Mesh 1}
variable {r i : ℕ} {L : Period} {δ : ℝ}
variable {s m d b j : ℕ} {B C D t u v : ℝ} {f : Probe}
variable {P : Probe → ℕ → ℝ → Prop}

def tailPositions (x : Fin (n+1) → ℕ) (j : Fin n) := x j.succ - (x 0 + 8)

def Apart (x : Fin n → ℕ) := ∀ j k, j < k → x j+8 ≤ x k

lemma peel {x : Fin (n+1) → ℕ} (q : Apart x) (u : Fin (n+1) → Probe) :
    line x u = moveBy (x 0) (follow 7 (u 0) (line (tailPositions x) (fun j => u j.succ))) := by
  apply same
  intro U
  change (∏ j, (u j).f (later (x j) U)) = (u 0).f (later (x 0) U) *
    ∏ j : Fin n, (u j.succ).f (later (tailPositions x j) (later 8 (later (x 0) U)))
  rw [Fin.prod_univ_succ]
  refine congrArg (_ * ·) (prod_congr rfl fun j _ => ?_)
  rw [double_later 8,double_later,tailPositions,Nat.add_sub_of_le (q 0 j.succ (Fin.succ_pos j))]

lemma apart_tail {x : Fin (n+1) → ℕ} (q : Apart x) : Apart (tailPositions x) := by
  intro j k h
  have a := q 0 j.succ (Fin.succ_pos j)
  have b := q j.succ k.succ (Fin.succ_lt_succ_iff.mpr h)
  unfold tailPositions
  omega

lemma segment_line (u : Fin n → Probe) (w : Fin n → ℝ)
    (v : ∀ j, block 7 2 (u j) ∧ P (u j) 1 (w j)) {x : Fin n → ℕ}
    (q : Apart x) (h : 0 < s) (l : ∀ j, x j+8 < s) :
    Segment 7 s P (line x u) n (∑ j, w j) := by
  induction n generalizing s with
  | zero =>
    refine ⟨.blank (s-1),by rw [Stack.steps,Nat.sub_add_cancel h],?_,?_⟩
    · apply same
      intro U
      simp [line,Stack.probeAt,Torus.Bridge.Strip.Mask.empty]
    simpa using (RowAt.blank (P:=P) (r:=7) (s-1))
  | succ n ih =>
    have a := l 0
    obtain ⟨y,d,g,b⟩ := ih (fun j => u j.succ) (fun j => w j.succ) (fun j => v j.succ)
      (apart_tail q) (show 0 < s-(x 0+8) by omega) (fun j => by
        have := l j.succ
        have e := q 0 j.succ (Fin.succ_pos j)
        unfold tailPositions
        omega)
    have j := RowAt.glue (RowAt.mark (v 0).1 one_pos (v 0).2) b
    have m : Segment 7 (s-x 0) P (follow 7 (u 0) (line (tailPositions x) (fun j => u j.succ)))
        (n+1) (∑ j, w j) := by
      refine ⟨Stack.glue (.mark _ (v 0).1) y,?_,?_,?_⟩
      · exact (show (Stack.glue (.mark _ (v 0).1) y).steps+1 = s-x 0 by
          simp only [Stack.steps]; omega)
      · rw [g]; rfl
      rw [Fin.sum_univ_succ]
      simpa only [Nat.add_comm 1 n] using j
    rw [peel q]
    simpa only [Nat.add_sub_of_le (show x 0 ≤ s by omega)] using m.prefix (x 0)

end Unpaired

end YMCS.Marked.Shell
end

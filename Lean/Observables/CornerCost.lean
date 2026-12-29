import CornerRound

/-!
# Three bounds on the price of rounding to whole cells
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.Corner
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart
open LengthChange (rect count Port)
variable {N : Shape} {a b j r s l n m t : ℕ} {β : ℝ} {k : ℤ}
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {F : AllMat (Row N) → WilsonSlice.Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}

variable {u v w c i : ℕ} {d e : Axis} {f g : Input → ℂ}
open Sewing (Encodes)



open Real Cyclic
open Torus.Vacuum Torus.Vacuum.Comparison
variable {P : Rigid.Order} {o : Axis} {L K : Axis → ℕ}
variable {R U : Axis → ℕ}

open Five.Exterior Five.Exterior.Slab.AlongTime
open Five.Exterior.Counts (Ready)
variable {M : ℝ} {z : ℕ}

lemma first_bound (h : Ready β l r (lengthOf s) M) (v : Fitting s L U)
    (p : d ≠ e) (q : d ≠ o) (m : e ≠ o) (a : U o ≤ U e) (b : U e ≤ U d) :
    resize β l L d (edge (cell s) U d) ≤ U d*log (r+1:ℝ) := by
  have w (x : Axis) (z : U x ≤ U d) : L x ∈ Set.Icc (lengthOf s) (2*edge (cell s) U d) :=
    ⟨(v.min x).trans (v.short _),(v.long x).trans (Nat.mul_le_mul_left 2 (Fitting.mono s z))⟩
  exact (move h.nn l _ p q m (h.floor.trans (v.min d)) (v.short d)).trans
    ((h.short (v.min d) (w e b) (w o (a.trans b))).trans
      (le_mul_of_one_le_left (log_nonneg (by simp)) (by exact_mod_cast v.positive d)))

lemma second_bound (h : Ready β l r (lengthOf s) M) (v : Fitting s L U)
    (p : d ≠ e) (q : d ≠ o) (m : e ≠ o) (a : U o ≤ U e) (b : U e ≤ U d) :
    resize β l (cut L (cell s) U d) e (edge (cell s) U e) ≤
      (U d:ℝ)*U e*(3*log (r+1:ℝ)) := by
  have g := move h.nn l (cut L (cell s) U d) p.symm m q (h.floor.trans (v.min e))
    (by rw [cut,Function.update_of_ne p.symm]; exact v.short e)
  simp only [cut,Function.update_self,Function.update_of_ne q.symm] at g
  have w := (h.one (v.min e) (Fitting.mono s b) (edge_cell s U d).le
    (y:=L o) ⟨(v.min o).trans (v.short _),(v.long o).trans
      (Nat.mul_le_mul_left 2 (Fitting.mono s a))⟩).1
  refine (g.trans w).trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (by positivity) ?_) ?_)
  · exact_mod_cast v.positive e
  exact mul_nonneg (by norm_num) (log_nonneg (by simp))

lemma third_bound (h : Ready β l r (lengthOf s) M) (v : Fitting s L U)
    (p : d ≠ e) (q : d ≠ o) (m : e ≠ o) (a : U o ≤ U e) (b : U e ≤ U d) :
    resize β l (cut (cut L (cell s) U d) (cell s) U e) o (edge (cell s) U o) ≤
      (U d:ℝ)*U e*U o*(9*log (r+1:ℝ)) := by
  have g := move h.nn l (cut (cut L (cell s) U d) (cell s) U e) q.symm m.symm p
    (h.floor.trans (v.min o))
    (by simp only [cut,Function.update_of_ne m.symm,Function.update_of_ne q.symm]; exact v.short o)
  simp only [cut,Function.update_self,Function.update_of_ne p] at g
  have w := h.two (v.min o) (Fitting.mono s (a.trans b)) (edge_cell s U d).le
    (Fitting.mono s a) (edge_cell s U e).le
  refine (g.trans w).trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (by positivity) ?_) ?_)
  · exact_mod_cast v.positive o
  exact mul_nonneg (by norm_num) (log_nonneg (by simp))

#print axioms first_bound
#print axioms second_bound
#print axioms third_bound

end YMCS.Marked.Corner

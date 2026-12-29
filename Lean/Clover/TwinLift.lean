import TwinDistribute
/-!
# A depth independent price for moving a terminal field in n equal rotations
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Paired
open YMCS.Torus
open YMCS.Level.PureGuard.Probe.Replica
variable {N : Shape} {k : ℤ} {β : ℝ} {n : ℕ}

open Vacuum Cells
variable {M L : Shape} {l : ℕ+} {T : Field M → Field N}

namespace Signal
open Comparison Slice Axes
open YMCS.Level.PureGuard
open YMCS.Torus.WilsonLoop.Time.Step

variable {I : Laws M} {n : ℕ} {V W : Field N} {J : Laws (Cells.fine l M)}

open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Marked.FiniteLevel.Depth
variable {j m : ℕ} {S : ℝ}

open Prediction


def charge (M : Shape) (β : ℝ) (n : ℕ) :=
  β * (Fintype.card (SlotE M):ℝ) * π^2 / (n:ℝ)^2

theorem lift (l : ℕ+) (V : Field M) (j : ℕ) (hn : 0 < n) (hb : 0 ≤ β) :
    ∃ U : Field (Thermal.grid l M j), (Axes.project l M j U)^n = V ∧
      2*level l β j * tax U ≤ charge M β n := by
  have a : 0 < l.val ^ j * n := Nat.mul_pos (pow_pos l.property _) hn
  choose Y hy py using fun e => Arc.roots (V e) a
  refine ⟨distribute l Y j,?_,?_⟩
  · rw [(distributed _ _ _).1,← pow_mul]
    exact funext fun e => by rw [Pi.pow_apply,hy]
  have b : tax Y ≤ (Fintype.card (SlotE M):ℝ)*(π^2/(2*(↑(l.val^j*n : ℕ):ℝ)^2)) := by
    have s := Finset.sum_le_sum (s:=univ) fun e _ => py e
    rwa [sum_const,card_univ,nsmul_eq_mul] at s
  rw [(distributed _ _ _).2.1,← mul_assoc]
  have p : 0 < (l.val:ℝ) := by exact_mod_cast l.property
  refine (mul_le_mul_of_nonneg_left b (by unfold level; positivity)).trans_eq ?_
  unfold level charge
  push_cast
  field_simp

#print axioms lift

end Signal

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Paired

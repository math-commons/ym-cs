import ParityProfileTheorem
/-!
# Accuracy of the phase matrix in any fixed relative band
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.ParityClover.Grid
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked YMCS.Marked.XJ.Match YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open Compatible.Carry
variable {l : ℕ+} {τ : ℝ} {g L : ℝ} {N M : Shape}

open Cluster Carry.Linked
variable (S : LadderScheme l τ 1) (r : Rule S.setup) (hL : 0 < L)
    {P : Cluster.Controls} {v m : ℕ+} {j u w b : ℕ} {a : ℝ}

variable {S r hL}
namespace Aligned
variable (A : Aligned S r hL g v P u w) (t : A.Path)

open PairStep.Inherited Bare
variable (q : t.Readings) (i : Fin (A.h.n+1))

abbrev Slot := Free (t.system i).l (t.system i).M

def discrepancy (j k : A.Slot t i) :=
  (t.system i).output *
    (Flow.estimateEntry (t.system i) (t.chart q i) (j,0) (k,0) -
      Flow.scalar (t.system i) (t.chart q i) j k)

def measurementCost (S : LadderScheme l τ 1) (b : ℕ) :=
  (34/3)/(24*S.setup.ε)^4 / radius l b

theorem local_row (hi : i ∈ A.block b) (j : A.Slot t i) :
    (∑ k, |A.discrepancy t q i j k| * matrixWeight (t.system i) j k) ≤
    measurementCost S b * running (L:=L) (separationIndex v l u) g := by
  obtain ⟨c⟩ := t.expansions
  have e := (Flow.bounds (s:=t.system i) (c i) (t.chart q i) j).2
  have p := output_pos (t.system i)
  have z := t.xpos i
  have scale : A.h.x i = running (L:=L) (separationIndex v l u) g * (t.system i).output :=
    t.ratio_eq i
  have m : radius l b ≤ A.h.x i := (mem_filter.mp hi).2.1
  let E := ∑ k, |Flow.estimateEntry (t.system i) (t.chart q i) (j,0) (k,0) -
    Flow.scalar (t.system i) (t.chart q i) j k| * matrixWeight (t.system i) j k
  have nn : 0 ≤ E := sum_nonneg fun k _ => mul_nonneg (abs_nonneg _) (weight_nn _ _)
  have rpos := radius_pos l b
  rw [scale] at m z
  have h := pos_of_mul_pos_left z p.le
  simp only [discrepancy,abs_mul,abs_of_pos p,mul_assoc,← mul_sum]
  rw [measurementCost,div_mul_eq_mul_div,le_div_iff₀ rpos]
  refine (mul_le_mul_of_nonneg_left m (mul_nonneg p.le nn)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right e h.le)
  change _ * E * _ ≤ _^2 * E * _
  exact le_of_eq (by ring)

#print axioms local_row
end Aligned
end YMCS.Torus.ParityClover.Grid
end

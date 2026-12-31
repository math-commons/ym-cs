import ParityFlowSums
/-!
# Grouping the response by symmetric shells about the physical separation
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

variable (q : t.Readings) (c : t.Expansions)

/-- In order, the matrix term, higher density terms, and propagated
odd sources evaluated from the preceding integrations. -/
def channel (i : Fin (A.h.n+1)) : Fin 3 → ℝ :=
  ![t.main q i,t.residual q i,t.transport q c i]

lemma channel_sum (i : Fin (A.h.n+1)) :
    ∑ j, A.channel t q c i j = t.responseAt q c i := by
  rw [Fin.sum_univ_three,t.components]
  rfl

lemma channel_le (i : Fin (A.h.n+1)) (j : Fin 3) :
    |A.channel t q c i j| ≤ t.variationAt q c i := by
  have a := abs_nonneg (t.main q i)
  have d := abs_nonneg (t.residual q i)
  have e := abs_nonneg (t.transport q c i)
  unfold variationAt
  fin_cases j
  · change |t.main q i| ≤ _
    linarith
  · change |t.residual q i| ≤ _
    linarith
  change |t.transport q c i| ≤ _
  linarith

def block (b : ℕ) := A.h.window (radius l b)

def bandSum (b : ℕ) (j : Fin 3) :=
  (∑ i ∈ A.block b, A.channel t q c i j) / distance L (fraction (separationIndex v l u))

def shell (b : ℕ) (j : Fin 3) := A.bandSum t q c (b+1) j - A.bandSum t q c b j

lemma member (hl : 2 < l.val) (hg : 0 < g) (b : ℕ) (i : Fin (A.h.n+1)) :
    i ∈ A.block b ↔ w ≤ i.val+b ∧ i.val < w+b :=
  middle_iff S r hL hl hg A.h A.length A.endpt A.exactPath i b

lemma nested (hl : 2 < l.val) (hg : 0 < g) (b : ℕ) : A.block b ⊆ A.block (b+1) := by
  intro i a
  rw [A.member hl hg] at a ⊢
  omega

theorem shells (hl : 2 < l.val) (hg : 0 < g) (b : ℕ) (j : Fin 3) :
    ∑ n ∈ range b, A.shell t q c n j = A.bandSum t q c b j := by
  have a : A.block 0 = ∅ := by
    ext i
    simp only [A.member hl hg,Finset.notMem_empty,iff_false]
    omega
  have h := sum_range_sub (fun n => A.bandSum t q c n j) b
  simpa only [shell,bandSum,a,sum_empty,zero_div,sub_zero] using h

#print axioms channel_sum
#print axioms shells
end Aligned
end YMCS.Torus.ParityClover.Grid
end

import ParityProfileStability
/-!
# A one-sided comparison by rows on the retained band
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

/-- The proposed phase matrices and allowances may vary with the step.
Only rows inside the retained band have to be checked. -/
structure Candidate (b : ℕ) where
  K : ∀ i, Flow.Kernel (t.system i)
  B : ∀ i, A.Slot t i → Axis → ℝ
  R : ∀ i, A.Slot t i → ℝ
  pos : ∀ i ∈ A.block b, ∀ j k, 0 ≤ B i j k
  dual : ∀ i ∈ A.block b, Flow.dual (q i) (B i)
  row : ∀ i ∈ A.block b,
    Flow.near (t.system i) (Flow.sample (t.system i) (t.chart q i) t.amplitude) (K i) (R i)

namespace Candidate
variable {A t q} (m : A.Candidate t q b)

def allowance (i : Fin (A.h.n+1)) :=
  ∑ j, ∑ k : Axis, m.B i j k * m.R i j

def upper :=
  (∑ i ∈ A.block b, (Flow.applyMatrix (q i) (m.K i) + m.allowance i +
    t.residual q i + t.transport q c i)) / distance L (fraction (separationIndex v l u))

theorem valid : A.measuredBand t q c b ≤ m.upper c := by
  apply div_le_div_of_nonneg_right _ (geom _ hL).distance_pos.le
  refine sum_le_sum fun i h => add_le_add ?_ le_rfl
  exact add_le_add (sub_le_iff_le_add'.mp
    (abs_le.mp (Flow.stability (q i) (m.dual i h) (m.row i h) (m.pos i h))).2) le_rfl

#print axioms valid
end Candidate
end Aligned
end YMCS.Torus.ParityClover.Grid
end

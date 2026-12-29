import PathProduct
import LayerRange
open Matrix Filter Finset Topology
open scoped Classical ComplexConjugate
namespace YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Moving.Retained.Path
noncomputable section
open Cells YMCS.Ward.Path YMCS.Ward YMCS.AnalyticHistory
open YMCS.AbsoluteSeries YMCS.SpatialCost YMCS.RowSubstitution
open YMCS.AbsoluteComposition YMCS.MeanSeries YMCS.Evaluation
open YMCS.KernelRows YMCS.Torus.WilsonFree
variable {l : ℕ+} {M : Shape} {r t d K C : ℝ} (h : 0 < r)
open scoped Matrix.Norms.L2Operator
open YMCS.SpectralRows
variable {θ s : ℝ} {F : Kernel (fine l M)}

open WilsonFree.Layers
variable {X Y : Mat l M} {G : Kernel (fine l M)}

variable (p : 0 ≤ t) (a : BoundAt h t K X F) (b : BoundAt h t C Y G)


include p in
lemma constant (w : Rows (geo l M h) (model M F) K) (k : 0 ≤ K) :
    BoundAt h t K (model M F) F := by
  refine ⟨k,w,w,?_⟩
  rw [sub_self]
  exact KernelRows.mono (KernelRows.zero _) (mul_nonneg k p)

include p in
lemma unit_bound (l : ℕ+) (M : Shape) :
    BoundAt h t 1 (1 : Mat l M) (1 : Kernel (fine l M)) := by
  rw [← model_one]
  exact constant h p (by rw [model_one]; exact KernelRows.one _) zero_le_one

include p a in
lemma BoundAt.power (n : ℕ) : BoundAt h t ((2*K)^n) (X^n) (F^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero,pow_zero]; exact unit_bound h p l M
  | succ n ih =>
    rw [pow_succ',pow_succ',pow_succ']
    exact BoundAt.times h p a ih

lemma mask_rows (f : Site (fine l M) → Prop) :
    Rows (geo l M h) (model M (screen f)) 1 := by
  apply SpectralRows.initial
  intro i
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · by_cases a : f i.1 <;> simp [screen,a]
  · intro j _ n
    simp [screen,Ne.symm n]

include p in
lemma masked (f : Site (fine l M) → Prop) :
    BoundAt h t 1 (model M (screen f)) (screen f) :=
  constant h p (mask_rows h f) zero_le_one
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Moving.Retained.Path

import WindowRemainder
import Mathlib.Topology.MetricSpace.Contracting

open Filter Finset Topology
open scoped Classical NNReal
namespace YMCS.ImplicitRows
noncomputable section
open AbsoluteSeries AbsoluteComposition SpatialCost RowSubstitution Evaluation
variable {I J Y : Type} [PseudoMetricSpace Y] [Finite Y]
    (p : I → Y) (q : J → Y) {r : ℝ} (hr : 0 ≤ r)
    (A : I → Series J) (N : I → Series (I ⊕ J)) (T : J → Series J)

def Rows (a : ℝ) (F : I → Series J) :=
  ∀ i, cost (w q hr {p i}) (F i) ≤ a

lemma row_norm {a : ℝ} (b : Rows p q hr a A) (i : I) : ‖A i‖ ≤ a :=
  (boundNorm _ _).trans (b i)

theorem closed [Fintype I] {a : ℝ} :
    IsClosed {F : I → Series J | Rows p q hr a F} := by
  apply IsSeqClosed.isClosed
  intro S X h t i
  exact SpatialCost.pass (w q hr {p i}) ((continuous_apply i).continuousAt.tendsto.comp t)
    (fun n => h n i)

lemma flat (F : Series J) (z : Y) :
    cost (w q (le_rfl : (0:ℝ) ≤ 0) {z}) F = ‖F‖ := by
  apply le_antisymm _ (boundNorm _ _)
  simpa [cost,w] using (absolute F).2

def step (X : I → Series J) (i : I) :=
  A i + subst (N i) (Sum.elim X T)

structure Small : Prop where
  source : Rows p q hr (1/4) A
  nonlinear : Rows p (Sum.elim p q) hr (1/8) N
  external : Rows q q hr (1/2) T

variable {p q hr A N T}
lemma joins (b : Rows q q hr (1/2) T) {X : I → Series J} (u : Rows p q hr (1/2) X) :
    Rows (Sum.elim p q) q hr (1/2) (Sum.elim X T) := by
  rintro (i|j)
  · exact u i
  exact b j

end
end YMCS.ImplicitRows

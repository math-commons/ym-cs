import CloverShellBlockGridDeep
/-! The signed price is bounded by the positive estimate on the same insertions. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Vacuum Torus.Vacuum.Comparison Torus.Vacuum.Forest.Repeated
open Torus.Vacuum.Slice.Continuation.Combined.Axial RegularCover
namespace MarkFlow
variable {l : ℕ+} {τ F D γ ε K μ : ℝ} {p : Setup l τ k}
variable {J I : Laws M} {m : ℕ}
open Torus.Cells Torus.Vacuum.Slice.Continuation
variable {W : Laws N} {T : Field N → ℂ}
variable {A : Channel N M} {t : ℝ} {u v : Field N → ℝ}
variable {N₂ : Shape} {A₂ : Channel N₂ M} {β₂ : ℝ} {T₂ : Field N₂ → ℂ}

def deepPrice (p : Setup l τ k) (A : Channel N M) (A₂ : Channel N₂ M)
    (β β₂ : ℝ) (J I : Laws M) (ε : ℝ) (T : Field N → ℂ) (T₂ : Field N₂ → ℂ) :=
  let c := expectation β k T
  layerComparison p A A₂ β β₂ J I ε (fun U => T U - c) (fun U => T₂ U - c)

theorem cross_depth (a : Active p A β J) (b : Active p A₂ β₂ I)
    (r : Relative p J I ε) (h : Continuous T) (w : Continuous T₂)
    (z : Z N β k ≠ 0) (y : Z N₂ β₂ k ≠ 0) :
    ‖expectation β₂ k T₂ - expectation β k T‖ ≤ deepPrice p A A₂ β β₂ J I ε T T₂ := by
  rw [← shift_expect w y]
  exact layer_comparison a b r (h.sub continuous_const) (w.sub continuous_const) z
    ((shift_expect h z _).trans (sub_self _))

theorem improved (p : Setup l τ k) (A : Channel N M) (A₂ : Channel N₂ M)
    (β β₂ : ℝ) (J I : Laws M) (ε : ℝ) (h : Continuous T) (w : Continuous T₂) :
    deepPrice p A A₂ β β₂ J I ε T T₂ ≤ depthCost p A A₂ β β₂ J I ε T T₂ := by
  unfold deepPrice depthCost layerComparison comparisonCost
  refine add_le_add (div_le_div_of_nonneg_right (layer_sharper _ _ _ _
    (w.sub continuous_const)) (norm_nonneg _)) ?_
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (norm_nonneg _)
  exact div_le_div_of_nonneg_right (layer_sharper _ _ _ _ (h.sub continuous_const)) (norm_nonneg _)
end MarkFlow

end YMCS.Marked.Shell
end

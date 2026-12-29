import CloverShellBlockGridJoint
import DepthComparison
/-! A common signed chart gives pointwise relative comparison, including the flat-set restriction. -/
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

def Relative (p : Setup l τ k) (J I : Laws M) (ε : ℝ) :=
  ∀ U, ‖reducedAt p I U - reducedAt p J U‖ ≤ ε * ‖reducedAt p J U‖

theorem relative_of_log (h : SectionOn p M)
    (r : ReadAt p γ D M F n J) (s : ReadAt p γ D M F m I)
    (v : Anchor p J (anchoredLog p J)) (w : Anchor p I (anchoredLog p I))
    (cap : ∀ u, ‖perLog p I u - perLog p J u‖ ≤ ε) (t : Forest.count M * ε ≤ 1) :
    Relative p J I (2*(Forest.count M * ε)) := by
  intro U
  by_cases a : Forest.flat p.r₀ U
  · obtain ⟨u,g,e⟩ := h.has a
    rw [s.inside a e,r.inside a e,v.2.2.2 u,w.2.2.2 u,
      mul_div_cancel_left₀ _ w.2.2.1,mul_div_cancel_left₀ _ v.2.2.1]
    refine close_exp ?_ t
    rw [← per_total,← per_total,← mul_sub,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg (Forest.count_pos M).le]
    exact mul_le_mul_of_nonneg_left (cap _) (Forest.count_pos M).le
  simp only [reducedAt,Set.indicator_of_notMem (show U ∉ Laws.flatSet M p.r₀ from a),
    sub_zero,norm_zero,mul_zero,le_refl]
end MarkFlow

end YMCS.Marked.Shell
end

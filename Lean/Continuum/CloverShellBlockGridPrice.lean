import CloverShellBlockGridNull
/-! Compare two full, physically scaled insertions after centering just the first one. No lower bound on accepted mass is needed. -/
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

def comparisonCost (p : Setup l τ k) (A : Channel N M) (A₂ : Channel N₂ M)
    (β β₂ : ℝ) (J I : Laws M) (ε : ℝ) (T : Field N → ℂ) (T₂ : Field N₂ → ℂ) :=
  omitCost A₂ p.r₀ β₂ k T₂ / ‖Z N₂ β₂ k‖ +
  ‖I.a 1 / Z N₂ β₂ k‖ *
    ((cost p I (fun U => conditional A₂ β₂ k T₂ U - conditional A β k T U) +
      ε * cost p J (conditional A β k T)) + omitCost A p.r₀ β k T / ‖J.a 1‖)

theorem zero_comparison (a : Active p A β J) (b : Active p A₂ β₂ I)
    (r : Relative p J I ε) (h : Continuous T) (w : Continuous T₂)
    (z : Z N β k ≠ 0) (x : expectation β k T = 0) :
    ‖expectation β₂ k T₂‖ ≤ comparisonCost p A A₂ β β₂ J I ε T T₂ := by
  have d := r.charges a b h w
  have e := a.zero_charge h z x
  have u := sub_le_iff_le_add.mp ((norm_sub_norm_le _ _).trans d)
  have m := b.estimate w
  have v := sub_le_iff_le_add.mp ((norm_sub_norm_le _ _).trans m)
  rw [norm_mul] at v
  refine v.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)))
  exact u.trans (add_le_add le_rfl e)
end MarkFlow

end YMCS.Marked.Shell
end

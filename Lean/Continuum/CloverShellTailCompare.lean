import CloverShellTailTrim
/-! The unrestricted probability of a bad next grid bounds the additional loss even with a signed incoming law. -/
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
open Unpaired
variable {q : Mesh 1} {L : Period}
variable {ι : Type*} {G : Filter ι} {Q R₂ : ι → Mesh 1}
variable {m₀ : ℕ+} {B C E K₀ σ D₀ V ρ : ℝ}
open Torus.ObservationGrid (Recipe)
variable {Z₁ Z₂ : ℂ} {j : ℕ} {s : Mesh 1}
variable {A₁ : Channel q.sides M} {A₂ : Channel s.sides M}
variable {T₁ : Field q.sides → ℂ} {T₂ : Field s.sides → ℂ}
variable {d : ℝ} {u₀ : Comparison.Budget}
variable {Y : Field N → ℂ} {f : Comparison.Test N}

open Torus.Vacuum.Comparison.Test in
theorem mask_le {s : ℝ} (c : Cut l M) (hs : 0 ≤ s) (t : ℝ)
    (U : Field (Torus.Cells.fine l M)) :
    ((maskCut c t).fail hs).w U ≤
      (Gate.before.test t c hs).w U +
      ((Gate.reject.test t c hs).w U + (Gate.after.test t c hs).w U) := by
  by_cases a : U ∈ Laws.flatSet _ t
  · refine le_add_of_nonneg_of_le ((Gate.before.test t c hs).lo U) ?_
    change (∫ V, Comparison.Test.joint (maskCut c t).reject (sure M) s U V ∂prior M) ≤
      (∫ V, Comparison.Test.joint c.reject (sure M) s U V ∂prior M) +
      (∫ V, Comparison.Test.joint (Cut.whole l M) (Forest.exterior M t) s U V ∂prior M)
    rw [← integral_add (Comparison.Test.joint_int _ _ hs U) (Comparison.Test.joint_int _ _ hs U)]
    refine integral_mono (Comparison.Test.joint_int _ _ hs U) ((Comparison.Test.joint_int _ _ hs U).add (Comparison.Test.joint_int _ _ hs U)) ?_
    intro V
    by_cases b : V ∈ Laws.flatSet M t
    · refine le_add_of_le_of_nonneg ?_ (Comparison.Test.joint_nn _ _ _ _ _)
      exact le_of_eq (by simp [Comparison.Test.joint,Cut.K,Cut.reject,maskCut,a,b])
    have e := Forest.exterior_one V (show ¬ Forest.flat t V from b)
    refine le_add_of_nonneg_of_le (Comparison.Test.joint_nn _ _ _ _ _) ?_
    exact (Comparison.Test.joint_le _ _ _ _ _).trans_eq (by simp [Comparison.Test.joint,Cut.K,Cut.whole,e])
  have v : (Gate.before.test t c hs).w U = 1 :=
    Forest.exterior_one U (show ¬ Forest.flat t U from a)
  rw [v]
  exact (((maskCut c t).fail hs).hi _).trans
    (le_add_of_nonneg_right (add_nonneg ((Gate.reject.test t c hs).lo _)
      ((Gate.after.test t c hs).lo _)))

end MarkFlow

end YMCS.Marked.Shell
end

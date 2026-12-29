import SignedFiveCountTail
import CloverShellCascadeReturn
/-! Reassign the two signed losses without charging their overlap twice. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}

open Torus.Vacuum.Forest Torus.Vacuum.Slice
open Torus.Vacuum.Colour YMCS.LatticePaths
open YMCS.TreeQuotient (segment rev)
open scoped Matrix.Norms.L2Operator
variable {M : Shape} {l : ℕ+} {v ρ : ℝ} {R : ℕ}
variable {s t : ℝ} {f : Comparison.Test M} {x : Site M}
variable {τ : ℝ}
variable {n : ℕ} {B u : ℝ} {y : Fin m → Site M} {P : Fin m → Comparison.Test M}
variable {A : Fin n → Field (Cells.fine l M) → ℂ} {z : Fin n → Site (Cells.fine l M)}
variable {q : Mesh 1} {j : ℕ}

open MarkFlow
variable {T : Field (Cells.fine l M) → ℂ} {D : Window l M}

lemma dropped (c : Cut l M) (p : 0 ≤ s) (h : Integrable T (prior _)) (V : Field M) :
    (Cut.whole l M).applyK s T V - c.applyK s T V = c.reject.applyK s T V := by
  rw [Cut.applyK,Cut.applyK,Cut.applyK,
    ← integral_sub ((Cut.whole l M).fiber p h V) (c.fiber p h V)]
  apply integral_congr_ae
  exact Eventually.of_forall fun U => by
    simp only [Cut.K,Cut.reject,Cut.whole,mul_one,mul_sub,sub_smul]

def inCore (D : Window l M) (τ B : ℝ) (T : Field (Cells.fine l M) → ℂ) :=
  ∫ V in Laws.flatSet M (radius B), D.cut.reject.applyK (B/τ) T V ∂prior M

theorem repartition (D : Window l M) (p : 0 ≤ B/τ) (h : Integrable T (prior _)) :
    defects D τ B p T = tally ((Cut.whole l M).applyK (B/τ) T)
        (Forest.exterior M (radius B)).w + inCore D τ B T := by
  have e : inCore D τ B T =
      (∫ V in Laws.flatSet M (radius B), (Cut.whole l M).applyK (B/τ) T V ∂prior M) -
        ∫ V in Laws.flatSet M (radius B), D.cut.applyK (B/τ) T V ∂prior M := by
    rw [← integral_sub ((Cut.whole l M).int_apply p h).integrableOn
      (D.cut.int_apply p h).integrableOn]
    simp only [inCore,dropped D.cut p h]
  change _ = signedEvent _ _ + _
  rw [defects,e,← MarkFlow.signed_step D.cut p h,← signed_last _ (D.cut.int_apply p h),
    ← signed_last _ ((Cut.whole l M).int_apply p h),Cut.exact p h]
  abel

end YMCS.Marked.Shell.LocalPhase
end

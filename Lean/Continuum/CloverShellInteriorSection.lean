import CloverShellInteriorCovariance
/-! The physical region reproduces the core acceptance exactly and yields a Haar section on free edges. -/
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
open Colour Real Comparison
variable {M N : Shape} {F : Field M → ℝ} {B r C c d u D t : ℝ}
variable {W : Laws N} {X Y : Laws M}
variable {f : Test M} {S T A z R : ℝ}
open Prediction Cells Schur.Estimate LatticePaths
variable {l : ℕ+} {s ρ τ : ℝ} {k : ℤ} {n : ℕ}
variable {I J : Laws (fine l M)}
variable {H K γ : ℝ} {M' N' : Shape} {W' : Laws N'} {X' Y' : Laws M'}

open scoped Matrix.Norms.L2Operator
open ScoreRows.Propagation.Assembly.Moving.Retained
open YMCS.Marked.Shell.MarkFlow (radius radius_zero radius_nn coreCut)
variable {U : Field (fine l M)} {V : Field M} {δ ε : ℝ}

lemma core_indicator (B : ℝ) (U : Field (fine l M)) (V : Field M)
    (p : (coreCut l M B).accept U V ≠ 0) : (coreCut l M B).accept U V = 1 := by
  obtain ⟨a,b,c⟩ := inside_core p
  change (if U ∈ Laws.flatSet _ (radius B) ∧ V ∈ Laws.flatSet _ (radius B) then
    (guardNoise l M (radius B)).accept U V else 0) = 1
  rw [if_pos ⟨a,b⟩]
  exact if_pos c

lemma core_project (B : ℝ) (U : Field (fine l M)) (V : Field M) :
    (coreCut l M B).accept (project l M U) V ≠ 0 ↔ (coreCut l M B).accept U V ≠ 0 := by
  have a : flat (radius B) (project l M U) ↔ flat (radius B) U := flat_frame _ _ _
  simp only [core_iff,a,LowNoise,same_prediction]

theorem core_window (l : ℕ+) (M : Shape) (B : ℝ) :
    (coreWindow l M B).cut = coreCut l M B := by
  have same : (coreWindow l M B).cut.accept = (coreCut l M B).accept := by
    funext U V
    simp only [Window.cut,coreWindow,Set.indicator,Set.mem_setOf_eq,core_project]
    split
    · next h => exact (core_indicator _ _ _ h).symm
    · next h => exact (not_ne_iff.mp h).symm
  generalize (coreWindow l M B).cut = c at *
  generalize coreCut l M B = d at *
  cases c
  cases d
  simp only at same
  subst_vars
  rfl

end
end YMCS.Torus.Vacuum.Forest

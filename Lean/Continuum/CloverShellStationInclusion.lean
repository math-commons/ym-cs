import CloverShellStationAdmissible
/-! Every window with the same physical identification accepts the full core, even for outputs outside the link neighborhood. -/
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape} {β τ : ℝ}
    {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
variable {r b t σ q d : ℝ}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
variable {B : Branch l M β τ A} {hr : 0 ≤ r}
  {X : Slot l M → OutputSeries M}


open scoped Matrix.Norms.L2Operator
open Forest (separation)
open Real
variable {V : Field M} {C₀ K S F P : ℝ}


open ScoreRows.Propagation.Assembly.Moving.Retained
variable {E : Branch l M β τ A} {s : Layer t} {n : ℕ}
open YMCS.Marked.Shell.MarkFlow (radius radius_zero radius_nn coreCut)

open Forest (Tall flat NearSpread restored_near coreWindow)
open Comparison
variable {m H α ε D L δ : ℝ} {w : Allowance}

variable {Y : Window l M}

def Includes (Y : Window l M) (F : ℝ) :=
  ∀ U V, (coreCut l M F).accept U V ≠ 0 → Y.cut.accept U V = 1

lemma accepts_rotated {U : Field (fine l M)} (e : (coreCut l M F).accept U V ≠ 0)
    (g : Frames M) : (coreCut l M F).accept (rotate (expand l M g) U) (rotate g V) ≠ 0 := by
  rw [Forest.core_iff] at e ⊢
  have a := Forest.noise_frame (expand l M g) U V (radius F)
  rw [corners_expand] at a
  exact ⟨(Forest.flat_frame _ _ _).mpr e.1,(Forest.flat_frame _ _ _).mpr e.2.1,a.mpr e.2.2⟩

lemma Includes.of_fit (v : FitsCore E w.q F ε)
    (h : ∀ V ∈ region M w, ∃ W : Form (Slice.bare l M τ (normalizedAction β A) V (E.center V)),
      Identifies Y W (√F)⁻¹ (F^ε))
    (g : ∀ V : Field M, flat (radius F) V → ∃ a, Small (w.q/2) (rotate a V)) :
    Includes Y F := by
  intro U V e
  obtain ⟨a,b⟩ := g _ (Forest.inside_core e).2.1
  obtain ⟨W,i⟩ := h _ (fits_region b)
  obtain ⟨X,f,k⟩ := v _ (interior_region (fits_region b)) W _ (accepts_rotated e a)
  have p := Forest.fiber_enter i f
  rw [k,Window.covariance,corners_expand] at p
  exact Set.indicator_of_mem ((Y.frames a _ _ (on_project _ _ _)).mp p) (fun _ => (1:ℝ))

end
end YMCS.Torus.Vacuum.Slice.Continuation


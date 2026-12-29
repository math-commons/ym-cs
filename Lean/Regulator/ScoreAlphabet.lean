import ForceDerivative

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
namespace ScoreRows
variable {F : Space2 l M → ℝ} (W : Form F)
variable {r α D : ℝ} (hr : 0 ≤ r)

open YMCS.AnalyticHistory
variable {β τ : ℝ} {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    (B : Branch l M β τ A) {σ t R K : ℝ}

variable (old : Solved τ (fine l M) β C A) (ht : 0 < τ)
    (H : Form (bare l M τ (normalizedAction β A) 1 1))

variable {b : ℝ} {G : Expansion l M}


def jointCL (l : ℕ+) (M : Shape) :
    (Letter l M → ℝ) →L[ℝ] Space M × Space2 l M :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v =>
      (assemble M (v ∘ Sum.inr), WithLp.toLp 2 fun j => WithLp.toLp 2 fun c => v (.inl (j,c)))
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

def force (l : ℕ+) (M : Shape) (β τ : ℝ) (A : Field (fine l M) → ℝ) (b : ℝ)
    (i : Slot l M) (v : Letter l M → ℝ) :=
  (-b⁻¹) • componentCL i.1 i.2 (grad l M β τ A (jointCL l M v))

def Represents (β τ : ℝ) (A : Field (fine l M) → ℝ) (b : ℝ) (G : Expansion l M) :=
  ∀ i, YMCS.LocalTaylor.Realizes (force l M β τ A b i) b (G i)

include old
lemma smooth (b : ℝ) (i : Slot l M) : ContDiffAt ℝ ω (force l M β τ A b i) 0 := by
  have a := grad_smooth old
  have e : ContDiffAt ℝ ω (grad l M β τ A) (jointCL l M 0) := by rwa [map_zero]
  exact (contDiffAt_const (c := -b⁻¹)).smul ((componentCL i.1 i.2).contDiff.contDiffAt.comp _
    (e.comp _ (jointCL l M).contDiff.contDiffAt))

include B in
lemma vanish (b : ℝ) (i : Slot l M) : force l M β τ A b i 0 = 0 := by
  have e := (grad_vanish B old).eq_of_nhds
  rw [selected_zero] at e
  rw [force,map_zero,show grad l M β τ A 0 = 0 from e,map_zero,smul_zero]

include ht in
lemma force_derivative (b : ℝ) (i : Slot l M) (v : Letter l M → ℝ) :
    fderiv ℝ (force l M β τ A b i) 0 v =
      (-b⁻¹) • componentCL i.1 i.2
        (H.op ((jointCL l M v).2 - response B (jointCL l M v).1)) := by
  have e : HasFDerivAt (grad l M β τ A) (fderiv ℝ (grad l M β τ A) 0) (jointCL l M 0) := by
    rw [map_zero]
    exact ((grad_smooth old).differentiableAt (by simp)).hasFDerivAt
  have h := (componentCL i.1 i.2).hasFDerivAt.comp _ (e.comp _ (jointCL l M).hasFDerivAt)
  rw [← grad_derivative B old ht H]
  exact DFunLike.congr_fun (h.const_smul (-b⁻¹)).fderiv v


end ScoreRows
end
end YMCS.Torus.Vacuum.Slice

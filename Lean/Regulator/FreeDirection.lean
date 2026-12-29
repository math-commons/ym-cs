import EnergyDots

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

open YMCS.SeriesGradient
variable {I : Type} [Fintype I] (L : I → Series (Letter l M)) {ρ : ℝ}
  (u : Letter l M → ℝ) (hu : ∀ j, |u j| ≤ 1)


def insertCL (l : ℕ+) (M : Shape) :
    Space2 l M →L[ℝ] (Letter l M → ℝ) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => Sum.elim (fun i => x i.1 i.2) 0
    map_add' := fun x y => by ext (j|j) <;> simp
    map_smul' := fun r x => by ext (j|j) <;> simp }

lemma decode (x : Space2 l M) : jointCL l M (insertCL l M x) = (0,x) := rfl

lemma insert_pulse (i : Slot l M) :
    insertCL l M (pulse i.1 i.2) = Pi.single (.inl i) 1 := by
  rcases i with ⟨j,c⟩
  funext t
  rcases t with ⟨k,d⟩|t
  · change (pulse j c) k d = _
    by_cases e : j = k
    · subst k
      by_cases f : c = d
      · subst d; simp [pulse,unitAxis]
      simp [pulse,unitAxis,Ne.symm f]
    simp [pulse,Ne.symm e]
  change (0:ℝ) = _
  simp

lemma test_axis (x : Space2 l M) (i : Slot l M) :
    inner ℝ x (pulse i.1 i.2) = x i.1 i.2 := by
  rw [PiLp.inner_apply,sum_eq_single i.1]
  · rw [pulse,PiLp.single_eq_same,PiLp.inner_apply,sum_eq_single i.2]
    · simp [unitAxis]
    · intro c _ e; simp [unitAxis,e]
    · simp
  · intro j _ e; simp [pulse,e]
  simp

lemma gradient_test (p : Space M × Space2 l M) (i : Slot l M) :
    score (energy l M β τ A) p (pulse i.1 i.2) =
      grad l M β τ A p i.1 i.2 := by
  rw [← test_axis,grad,InnerProductSpace.toDual_symm_apply]


end ScoreRows
end
end YMCS.Torus.Vacuum.Slice

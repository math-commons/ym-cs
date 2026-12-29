import RealScoreStep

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

variable (repr : Represents β τ A b G) (p : 0 < b) (s : 0 < σ) (d : σ ≤ 1)
    (a : 0 ≤ t) (e : t ≤ 1/2)
    (u : AngleSlot M → ℝ) (hu : ∀ j, |u j| ≤ 1)

variable (small : ImplicitRows.Small loc (rawMark l M) hr (lin B t) (nl H σ G) (extRows M t))
  {X : Slot l M → OutputSeries M} (costs : Rows loc (rawMark l M) hr (1/2) X)
  (fixed : ImplicitRows.step (lin B t) (nl H σ G) (extRows M t) X = X)


def value (X : Slot l M → OutputSeries M) (u : AngleSlot M → ℝ) (hu : ∀ j, |u j| ≤ 1)
    (i : Slot l M) := (readRows (unitPoint u hu) X i).re

include old ht repr p s d a e
lemma exact_equation (x : Slot l M → ℝ) (hx : ∀ j, |x j| ≤ 1/2) :
    Solves (lin B t) (nl H σ G) (extRows M t) (unitPoint u hu) (fun j => x j) ↔
    grad l M β τ A (pair σ b t u x) = 0 := by
  change (∀ i, (x i:ℂ) = ImplicitRows.next _ _ _ _ _ i) ↔ _
  simp_rw [value_step B old ht H repr p s d a e u hu x hx]
  constructor
  · intro r
    have w : vector x = vector x - (σ*b)⁻¹ • inverse H
        (grad l M β τ A (pair σ b t u x)) := by
      ext j k
      exact Complex.ofReal_injective (r (j,k))
    have f := (sub_eq_self.mp w.symm)
    have g := (smul_eq_zero.mp f).resolve_left (by positivity)
    have z : Function.Surjective (inverse H) := fun y => ⟨H.op y,left H y⟩
    exact (LinearMap.injective_iff_surjective.mpr z) (g.trans (map_zero _).symm)
  intro r i
  rw [r,map_zero,smul_zero,sub_zero]
  rfl

include small costs fixed in
theorem real_value (i : Slot l M) :
    readRows (unitPoint u hu) X i = (value X u hu i:ℂ) := by
  apply real_fixed small _ (small_read costs _) (solve_read small costs fixed _)
  intro x hx j
  rw [value_step B old ht H repr p s d a e u hu x hx]
  rfl


end ScoreRows
end
end YMCS.Torus.Vacuum.Slice

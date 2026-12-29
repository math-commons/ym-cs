import ScoreEquation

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


include costs in
lemma half_cube (i : Slot l M) : |value X u hu i| ≤ 1/2 :=
  (Complex.abs_re_le_norm _).trans (small_read costs _ i)

include old ht repr p s d a e small costs fixed
theorem on_cube :
    grad l M β τ A (pair σ b t u (value X u hu)) = 0 ∧
    (∀ x, (∀ i, |x i| ≤ 1/2) → grad l M β τ A (pair σ b t u x) = 0 → x = value X u hu) := by
  have h := solve_read small costs fixed (unitPoint u hu)
  have r := funext (real_value hr B old ht H repr p s d a e u hu small costs fixed)
  constructor
  · apply (exact_equation B old ht H repr p s d a e u hu _ (half_cube hr u hu costs)).mp
    rw [← r]
    exact h
  intro x hx g
  have k := (exact_equation B old ht H repr p s d a e u hu x hx).mpr g
  have d₀ (i) : ‖(x i:ℂ)‖ ≤ 1/2 := by simpa using hx i
  have c := ImplicitRows.unique small _ d₀ (small_read costs _) k h
  rw [r] at c
  exact funext (fun i => Complex.ofReal_injective (congrFun c i))


end ScoreRows
end
end YMCS.Torus.Vacuum.Slice

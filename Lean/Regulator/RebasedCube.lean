import RebasedForce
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

open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
variable {ρ y K D : ℝ}


variable {u v a : ℝ}

variable {P : Field (fine l M) → ℝ} (B₀ : Branch l M β τ A)
  (eqn : P =ᶠ[𝓝 1] A)
open YMCS.AnalyticHistory
variable (old : Solved τ (fine l M) β C A) (ht : 0 < τ)
    (H : Form (bare l M τ (normalizedAction β A) 1 1)) {G : ScoreRows.Expansion l M}
variable (repr : ScoreRows.Represents β τ P b G) (p : 0 < b) (s : 0 < σ) (d₀ : σ ≤ 1)
    (a₀ : 0 ≤ t) (e : t ≤ 1/2)
    (w : AngleSlot M → ℝ) (hw : ∀ j, |w j| ≤ 1)

variable (small : ImplicitRows.Small loc (rawMark l M) hr (lin B₀ t) (nl H σ G) (extRows M t))
    (costs : Rows loc (rawMark l M) hr (1/2) X)
    (fixed : ImplicitRows.step (lin B₀ t) (nl H σ G) (extRows M t) X = X)


include eqn old ht repr p s d₀ a₀ e
lemma rebase_equation (x : Slot l M → ℝ) (hx : ∀ j, |x j| ≤ 1/2) :
    Solves (lin B₀ t) (nl H σ G) (extRows M t) (unitPoint w hw) (fun j => x j) ↔
    grad l M β τ P (pair σ b t w x) = 0 := by
  change (∀ i, (x i:ℂ) = ImplicitRows.next _ _ _ _ _ i) ↔ _
  simp_rw [rebase_step B₀ eqn old ht H repr p s d₀ a₀ e w hw x hx]
  constructor
  · intro r
    have w : vector x = vector x - (σ*b)⁻¹ • inverse H
        (grad l M β τ P (pair σ b t w x)) := by
      ext j k
      exact Complex.ofReal_injective (r (j,k))
    have f := (sub_eq_self.mp w.symm)
    have g := (smul_eq_zero.mp f).resolve_left (by positivity)
    have z : Function.Surjective (inverse H) := fun y => ⟨H.op y,ScoreRows.left H y⟩
    exact (LinearMap.injective_iff_surjective.mpr z) (g.trans (map_zero _).symm)
  intro r i
  rw [r,map_zero,smul_zero,sub_zero]
  rfl

include small costs fixed in
theorem rebase_real (i : Slot l M) :
    readRows (unitPoint w hw) X i = (value X w hw i:ℂ) := by
  apply real_fixed small _ (small_read costs _) (solve_read small costs fixed _)
  intro x hx j
  rw [rebase_step B₀ eqn old ht H repr p s d₀ a₀ e w hw x hx]
  rfl

include small costs fixed in
theorem rebase_cube :
    grad l M β τ P (pair σ b t w (value X w hw)) = 0 ∧
    (∀ x, (∀ i, |x i| ≤ 1/2) → grad l M β τ P (pair σ b t w x) = 0 → x = value X w hw) := by
  have h := solve_read small costs fixed (unitPoint w hw)
  have r := funext (rebase_real B₀ eqn old ht H repr p s d₀ a₀ e w hw small costs fixed)
  constructor
  · apply (rebase_equation B₀ eqn old ht H repr p s d₀ a₀ e w hw _ (half_cube hr w hw costs)).mp
    rw [← r]
    exact h
  intro x hx g
  have k := (rebase_equation B₀ eqn old ht H repr p s d₀ a₀ e w hw x hx).mpr g
  have d₀₀ (i) : ‖(x i:ℂ)‖ ≤ 1/2 := by simpa using hx i
  have c := ImplicitRows.unique small _ d₀₀ (small_read costs _) k h
  rw [r] at c
  exact funext (fun i => Complex.ofReal_injective (congrFun c i))

end
end YMCS.Torus.Vacuum.Slice.Continuation

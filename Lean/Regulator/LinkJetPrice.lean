import ChartJets
/-! One local price for both blocks. The mismatch series and its
evaluation cost are uniform over all incoming actions. -/
set_option autoImplicit false
open Filter Topology Finset
open scoped ContDiff Classical
namespace YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity
noncomputable section
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
open Cells Schur.Window Schur.Window.Density Assembly
namespace Mixed
variable {N : Shape} {β τ : ℝ} {F : Field N → ℝ} {C : Schur.Cov N}

open Metric
variable {l : ℕ+} {M : Shape} {A : Field (fine l M) → ℝ}
    {D : Schur.Cov (fine l M)} (B : Branch l M β τ A)
variable {p : ℕ} {ρ δ K : ℝ}
open YMCS.Stationary YMCS.HighForm.Series Germ
open Assembly.Moving

namespace Susceptibility
open YMCS.Stationary.Reduced

open Continuation
open YMCS.Pointwise
variable {b r U V X : ℝ} {d : Prop}
variable {R G : ℝ}

def linkPrice (τ b U R : ℝ) :=
  ‖((τ⁻¹ * b⁻¹ * (4 * b⁻¹) : ℝ) : ℂ)‖ * (chainPrice (‖(16:ℝ)*b⁻¹‖ * R) * U)

lemma linkPrice_nonneg (τ b : ℝ) (a : 0 ≤ U) (p : 0 ≤ R) : 0 ≤ linkPrice τ b U R := by
  unfold linkPrice chainPrice
  positivity

structure Blocks (d : Prop) (B : Branch l M β τ A) (r V : ℝ) : Prop where
  direct : ∀ e c, Jets d unit (immediate B e c) (V * rateAt l r e (.inr c))
  cross : ∀ e i, Jets d unit (column B e i) (V * rateAt l r e (.inl i))

lemma read_real {f : Vars M → ℝ} {g : Vars M → ℂ}
    (q : Complex.ofRealCLM ∘ f =ᶠ[𝓝 0] g) (a : Jets d unit g V) : Jets d unit f V := by
  have t (x : ℂ) : ‖Complex.reCLM x‖ ≤ 1 * ‖x‖ := by
    rw [one_mul,Real.norm_eq_abs]
    exact Complex.abs_re_le_norm _
  rw [← one_mul V]
  refine (a.map Complex.reCLM t zero_le_one).congr ?_
  filter_upwards [q] with x e
  rw [Function.comp_apply,← e]
  rfl

theorem local_blocks (old : Solved τ (fine l M) β D A) (ht : 0 < τ)
    (data : LocalData l r b U) (a : 1 ≤ R) (h : ∀ i, Jets d unit (freeValue B i) R) :
    Blocks d B r (linkPrice τ b U R) := by
  have s := scaled_jets B old ht b h a
  have aux (e : AngleSlot M) (j : Letter l M) (T : Series (Letter l M))
      (p : ‖partialRow (partialRow T (.inr e)) j‖ ≤ U * rateAt l r e j) :
      Jets d unit (twiceAt τ b T e j ∘ atStationary B) (linkPrice τ b U R * rateAt l r e j) := by
    have g := priced_series _ s (chart_zero B b) ((τ⁻¹ * b⁻¹ * (4 * b⁻¹) : ℝ) : ℂ) p
    rw [linkPrice,mul_assoc _ (_ * U) _,mul_assoc _ U _]
    exact g
  constructor
  · intro e c
    obtain ⟨T,q,k⟩ := data M e
    exact read_real (link_low B old e c q) (aux e _ T (k _))
  · intro e i
    obtain ⟨T,q,k⟩ := data M e
    exact read_real (link_high B old e i q) (aux e _ T (k _))

end Susceptibility

end Mixed
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity

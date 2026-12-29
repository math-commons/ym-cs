import RectPoly
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
noncomputable section
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
open Comparison Comparison.Window
open MeasureTheory Angular
open Forest (Profile LawIndex component)
open Propagation.Assembly.Moving.Sequence (Level Prefix Coupled Sub)
open YMCS.Ward YMCS.Vertices
open Propagation.Assembly.Moving.Sequence
open Retained
open Forest (Tall count)
namespace Combined.Axial
open Real
variable {l : ℕ+} {τ F D V a : ℝ} {k : ℤ} {M : Shape} {n : ℕ} {p : Setup l τ k}

open Forest.Repeated
namespace RegularCover
variable {N : Shape} {δ t b c μ η γ ξ B K r σ β : ℝ} {s : Rect M N} {m : ℕ}
variable {C Z L : ℝ}

/-- Initial hypothesis on the unintegrated Wilson determinant. Constants
may depend on the level but not on the degree or on either grid. -/
def Launch (k : ℤ) (t c Z L : ℝ) :=
  ∀ {M N : Shape} (s : Rect M N), ∀ m : ℕ, Tall m M → 4 ≤ m → ∀ β : ℝ,
    CoupledLaw s t c (Z*count N*exp (-(L*m))) (fun U => β*Torus.energy U)
      (fun V => β*Torus.energy V) (Laws.start M β k) (Laws.start N β k)

def Affordable (l : ℕ+) (a F δ η γ D Z L σ : ℝ) :=
  4 ≤ σ*F ∧ F ≤ exp (σ*F/2) ∧ ∀ {M N : Shape} (s : Rect M N), SideFloor a F M →
    ∃ m : ℕ, Tall m M ∧ 4 ≤ m ∧ Z*count N*exp (-(L*m)) ≤ count N*exp (-(σ*F)) ∧
      ∀ R, R^2 ≤ δ^2*exp (σ*F/2) → Fits l s m η γ D R (σ*F) (count (fine l N)*exp (-(σ*F*l.val)))

lemma scale_limit (q : 0 < a) (g : 0 < γ) (e : 0 < η) (w : 0 < L) :
    ∃ σ : ℝ, 0 < σ ∧ 16*σ ≤ γ*a/2 ∧ 16*σ ≤ η*a/2 ∧ 16*σ ≤ L*a := by
  let C := min (γ*a/2) (min (η*a/2) (L*a))
  refine ⟨C/16,by unfold C; positivity,?_⟩
  rw [show 16*(C/16) = C by ring]
  exact ⟨min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _)⟩

lemma Threshold (hl : 16 ≤ l.val) (q : 0 < a)
    (g : 0 < γ) (e : 0 < η) (w : 0 < L) (δ D Z : ℝ) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ᶠ F : ℝ in atTop, Affordable l a F δ η γ D Z L σ := by
  obtain ⟨σ,p,x,y,b⟩ := scale_limit q g e w
  refine ⟨σ,p,?_⟩
  filter_upwards [affordable l p δ γ D Z,higher 4 q,eventually_gt_atTop (0:ℝ)]
    with F h f u
  obtain ⟨hc,ha,h₁,h₂,h₃,h₄,cost,big⟩ := h
  refine ⟨ha,big,?_⟩
  intro M N s t
  obtain ⟨m,m₀,j⟩ := smallest t
  have f₀ : (4:ℝ) ≤ m := f.trans j
  refine ⟨m,m₀,by exact_mod_cast f₀,?_,fun R hr =>
    fits s hl (hr.trans hc) ha (le_trans (mul_le_mul_of_nonneg_left hr
      (by unfold Comparison.multiplicity; positivity)) h₁) h₂ h₃ h₄ ?_ ?_⟩
  · have t₁ : 16*(σ*F) ≤ L*m := by
      linarith only [mul_le_mul_of_nonneg_right b u.le,mul_le_mul_of_nonneg_left j w.le]
    rw [mul_comm Z,mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((shrink (by positivity) cost t₁).trans (exp_le_exp.mpr (by linarith only [ha])))
      (Forest.count_pos N).le
  · linarith only [mul_le_mul_of_nonneg_right y u.le,mul_le_mul_of_nonneg_left j e.le]
  · linarith only [mul_le_mul_of_nonneg_right x u.le,mul_le_mul_of_nonneg_left j g.le]

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation

import DepthLower
import TowerRead

/-! Preserve the mass estimate for every admissible upper reading. -/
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

variable {N : Shape} {γ K μ σ T T₀ T₁ T₂ x y z : ℝ}
  {Q : ℕ → (ℕ → Level) → Prop}

variable {G H : Shape} {m : ℕ+} {B : ℝ} {j : ℕ}
variable {A C E b d ρ : ℝ} {u : Comparison.Budget}

variable {D' C' : ℝ} {m₀ : ℕ}

open YMCS.SignedCover.TiltDisk
variable {J : Laws M} {J' : Laws N} {s : Rect M N}


variable {P : AngleBox M p.c → ℂ} {U : Field M}
open YMCS.Depth

def Priced (p : Setup l τ k) (γ D a V b : ℝ) :=
  ∀ᶠ F in atTop, ∀ M, WindowSize a (V*fraction a) F M →
    ∀ n {N} {Y : Laws N}, ReadAt p γ D N F n Y → ∀ s : Rect M N,
      Integrable (topCap p s Y) (prior M) →
      MassBound (prior M) (topCap p s Y) (2*exp (b*fraction a*F))

theorem Witnesses.priced (c₀ : ComplexWindow p γ D σ T₀) (w : Witnesses p γ D V d C)
    (an : ∀ {M F n J}, ReadAt p γ D M F n J → Anchor p J (anchoredLog p J))
    (inside : Inner p m₀) (q : 0 < b) (q₁ : 16*b ≤ σ) (q₂ : 64*b ≤ d)
    (v : 0 < B) (v₁ : B ≤ V) (v₂ : 2* |C| *B ≤ b) (ha : 0 < a) :
    Priced p γ D a B b := by
  obtain ⟨A,i,j⟩ := w _ ha
  have h := fraction_pos ha
  have u : 0 < σ := by linarith
  filter_upwards [j,budget_for a ha q v₂ v i p.base,eventually_ge_atTop p.B,higher T₀ ha,
    enough_side u ha,higher 5 (mul_pos q h),smaller_exp (mul_pos u ha) (B*fraction a),
    higher m₀ ha] with F x y l₀ t e g d₁ a₀ M m n N Y h₅ s₀ y₀
  have f := zero_lt_one.trans_le (p.large.trans l₀)
  have z : WindowSize a V F M := ⟨m.1,m.2.trans (mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_right v.le (min_le_left _ _)).trans v₁) (by positivity))⟩
  obtain ⟨J,o⟩ := x M z n
  have s : SectionOn p M := inside M (fun i => by exact_mod_cast a₀.trans (m.1 i))
  exact o.mass (an o.1) c₀ s₀ h₅ s t e m.1 f g (rate_local ha q₁ q m f d₁)
    (rate_saved ha q₂ q f) (y _ m) y₀

lemma priced_grid (hl : 32 ≤ l.val) (ht : 0 < τ)
    (budget : FoldBudget l k p.t p.c (rateOut p.s₂) γ D K μ)
    {K' : ℝ} (q : ReadyAlong p (p.dataAt γ D) m D' C E K') (inside : Inner p m₀) :
    ∃ b V : ℝ, 0 < b ∧ 0 < V ∧ ∀ a, 0 < a →
      SingleGrid p γ D a V b ∧ Priced p γ D a V b := by
  obtain ⟨an,σ,T,W,d,L,hσ,hW,hd,w,h⟩ := usable hl ht budget q
  have i := fun F f n => coherent w q.2.1 budget hσ (F := F) f n
  let b := min (σ/16) (d/64)
  have z : 0 < b := by unfold b; positivity
  have t : 16*b ≤ σ := by linarith only [show b ≤ σ/16 from min_le_left _ _]
  have v : 64*b ≤ d := by linarith only [show b ≤ d/64 from min_le_right _ _]
  obtain ⟨V,f,x,y⟩ := ledger_radius hW z L
  have u := h.finite_cover w an i z t v f x y
  exact ⟨b,V,z,f,fun _ ha => ⟨u.common q.2.1 inside hσ f ha,
    h.priced w an inside z t v f x y ha⟩⟩

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation

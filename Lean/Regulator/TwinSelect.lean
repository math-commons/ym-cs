import TwinRun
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

lemma root_error (q : 0 < σ) (v : 0 < d) (V L : ℝ) :
    Tendsto (rootError d V σ L) atTop (𝓝 0) := by
  have x := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 (d/8)
    (by positivity)).const_mul 2
  simp only [rpow_zero,one_mul,neg_mul,mul_zero] at x
  unfold rootError
  simpa only [zero_mul,add_zero] using x.add ((cover_decay V (half_pos q)).mul_const (exp L))

def SingleHistory (p : Setup l τ k) (γ D a : ℝ) :=
  ∃ e : ℝ → ℝ, Tendsto e atTop (𝓝 0) ∧
    ∀ᶠ F in atTop, ∀ {M N : Shape} (s : Rect M N), Forest.count N = 2*Forest.count M →
      WindowSize a (54*a^3) F M → SectionOn p M → ∀ n {J' : Laws N},
        ReadAt p γ D N F n J' → Paid p γ D F n s J' (e F)

theorem Usable.single (g : Usable p γ D) (v : 0 < V) :
    ∃ a, 0 < a ∧ 54*a^3 ≤ V ∧ SingleHistory p γ D a := by
  obtain ⟨i,σ,T,W,d,C,q,h,z,w,b⟩ := g
  obtain ⟨a,t,e,m⟩ := target_radius (lt_min v h) q C
  obtain ⟨A,j,u⟩ := b _ t
  have r := mul_pos q t
  refine ⟨a,t,e.trans (min_le_left _ _),_,root_error r z (54*a^3) (p.base+A*(54*a^3)),?_⟩
  filter_upwards [u,enough_side q t,higher T t,eventually_gt_atTop 0,
    (cover_decay (54*a^3) r).eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))]
    with F y g' g₁ g₂ g₃
  intro M N s c f o n J' d'
  have l₀ : WindowSize a W F M := ⟨f.1,f.2.trans (mul_le_mul_of_nonneg_right
    (e.trans (min_le_right _ _)) (by positivity))⟩
  obtain ⟨J,g₄⟩ := y M l₀ n
  exact g₄.recover w (i g₄.1) (i d') d' c g₁ g₂ g' o f m j g₃ s

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation

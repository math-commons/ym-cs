import UnitRobust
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

variable {α β δ ζ : ℂ} {S h : ℝ}

variable {W : Shape → ℂ} {i : LawIndex} {j₀ : ℕ}

variable {cen : ℝ → ℕ → LawIndex → ℂ}
open Torus.ObservationGrid (SurfaceBound)
open Torus.Bridge.Chart (area)
open YMCS.Torus.ShortTrace
variable {R : ℝ}
variable {Q₀ : Shape → ℂ} {f₀ : Shape → ℝ}

variable {δ₁ B₀ : ℝ}

variable {j₁ L : ℝ}
variable {Qhist : ℝ → ℕ → Shape → ℂ}
lemma CommonPeriod.data (h : CommonPeriod p γ D V) (a : 0 < R)
    (q : 8*R^3 ≤ V*fraction R) :
    ∃ d, 0 < d ∧ Measurements p γ D R d (periodicZ p γ D) := by
  obtain ⟨b,y,m⟩ := h.2
  obtain ⟨_,_,g⟩ := m _ a
  have t := fraction_pos a
  refine ⟨4*(b*fraction R),by positivity,?_⟩
  filter_upwards [g,eventually_gt_atTop (0:ℝ)] with F s f n M j
  have v : WindowSize R (V*fraction R) F M :=
    ⟨j.1,j.2.trans (mul_le_mul_of_nonneg_right q (by positivity))⟩
  obtain ⟨_,_,_,J,_,_,e,_,x,_⟩ := (s.2 _ v).2 n
  exact ⟨J,e,by rwa [mul_assoc (4:ℝ)]⟩

lemma reconstructed_local {E : ℝ → Table → Table}
    (h : ∀ M, WindowSize R (8*R^3) F M → W M = Q₀ M) :
    reconstructed R F E W = reconstructed R F E Q₀ := by
  have x : inlet R F W = inlet R F Q₀ := by
    funext M
    by_cases u : WindowSize R (8*R^3) F M
    · simp only [inlet,if_pos u,h _ u]
    simp only [inlet,if_neg u]
  have y : samples R F W = samples R F Q₀ := by
    funext i j k
    simp only [samples,siteFactor,x]
  funext M
  simp only [reconstructed,tableValue,siteFactor,x,y]

def AnyPhysical (p : Setup l τ k) (γ D : ℝ) :=
  ∃ U V, 0 < U ∧ 0 < V ∧ ∀ R, 0 < R → 8*R^3 ≤ U → 8*R^3 ≤ V*fraction R →
    (∃ d Q, 0 < d ∧ FiniteInputs p γ D R d Q) ∧
    (∃ d, 0 < d ∧ Measurements p γ D R d (periodicZ p γ D)) ∧
    ∀ L d, 0 < L → 0 < d → Robust p γ D R L d

lemma physical_reconstruction (t : SurfaceBound k) (c : CapControl p γ D D' B d)
    (a : 0 < V) (h : JointResult p γ D V) : AnyPhysical p γ D := by
  obtain ⟨_,g,σ,T₀,cen,u,q,_⟩ := h
  refine ⟨B,V,c.1,a,?_⟩
  intro R y z x
  obtain ⟨Q,w⟩ := c.inputs y z
  have v : 0 < d/8 := div_pos c.2.1 (by norm_num)
  exact ⟨⟨d/8,Q,v,w⟩,g.data y x,fun _ _ l i => w.read.recover y v q u t l i⟩

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation

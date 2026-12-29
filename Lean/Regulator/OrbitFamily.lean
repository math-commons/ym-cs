import OrbitPrice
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

lemma Approaches.zero (x : Approaches p γ D σ T₀ F n P)
    (q : 0 < σ) (r : Along p (p.dataAt γ D)) (f : p.B ≤ F)
    (h : ∀ {N} {J : Laws N}, ReadAt p γ D N F n J → Anchor p J (anchoredLog p J)) :
    P (origin p M) = 0 := by
  choose Y b using fun j => realized_path r f n (expand M j)
  have w := (x.along q b).tendsto_at (origin p M)
  apply tendsto_nhds_unique w
  refine tendsto_const_nhds.congr (fun j => ?_)
  have a : pulledBox (expands M j) (origin p M) = origin p _ := by
    apply Subtype.ext
    exact map_zero _
  rw [a,perLog,(h (b j)).2.1,zero_div]

def CoherentAt (p : Setup l τ k) (γ D σ T F : ℝ) (n : ℕ) :=
  let Z := repeatedLog p γ D F n
  (∀ M, Continuous (Z M) ∧ Z M (origin p M) = 0 ∧ Consistent p (Z M) ∧
    Approaches p γ D σ T F n (Z M)) ∧
  ∀ {M N} (s : Rect M N) (u : AngleBox M p.c), Z N (pulledBox s u) = Z M u

theorem coherent (w : ComplexWindow p γ D σ T₀) (r : Along p (p.dataAt γ D))
    (budget : FoldBudget l k p.t p.c (rateOut p.s₂) γ D K μ)
    (q : 0 < σ) (f : p.B ≤ F) (n : ℕ) :
    CoherentAt p γ D σ T₀ F n := by
  have h (M) : Continuous (repeatedLog p γ D F n M) ∧
      Approaches p γ D σ T₀ F n (repeatedLog p γ D F n M) := by
    obtain ⟨P,b,z⟩ := w.periodic r budget q f n M
    rw [z.canonical q r f]
    exact ⟨b,z⟩
  have v {N} {J : Laws N} (j : ReadAt p γ D N F n J) := j.anchored budget
  exact ⟨fun M => ⟨(h M).1,(h M).2.zero q r f v,(h M).2.orbit r f q v,(h M).2⟩,
    fun s u => (h _).2.pull (h _).2 r f q s u⟩

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation

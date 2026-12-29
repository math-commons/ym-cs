import TowerReturn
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

/-- At fixed upper bound on F the grid is chosen before F, n and the
entire set of input boxes. Any retained history there is sufficient. -/
def SingleGrid (p : Setup l τ k) (γ D a V b : ℝ) :=
  ∃ F₀ : ℝ, ∀ B : ℝ, ∃ N : Shape, ∀ F : ℝ, F₀ ≤ F → F ≤ B →
    ∀ n : ℕ, (∃ Y, ReadAt p γ D N F n Y) ∧
    ∀ M : Shape, WindowSize a (V*fraction a) F M →
      Rect M N ∧ ∀ (s : Rect M N) {Y}, ReadAt p γ D N F n Y →
        Consistent p (topLog p s Y) ∧ Estimates p γ D F n M (b*fraction a*F) (topCap p s Y)

theorem UpperReturn.common (w : UpperReturn p γ D b V σ T₀)
    (r : Along p (p.dataAt γ D)) (inside : Inner p m₀)
    (u : 0 < σ) (q : 0 < V) (ha : 0 < a) : SingleGrid p γ D a V b := by
  obtain ⟨F₀,h⟩ := eventually_atTop.1 ((w _ ha).and
    ((eventually_ge_atTop p.B).and (higher m₀ ha)))
  refine ⟨F₀,?_⟩
  intro B
  obtain ⟨N,⟨T,t,f,h₁,h₂⟩,covers⟩ := ceilings σ T₀ B (V*fraction a*B^3) u
  refine ⟨N,?_⟩
  intro F e y n
  obtain ⟨m,g,j⟩ := h _ e
  have v := zero_lt_one.trans_le (p.large.trans g)
  refine ⟨realized_path r g n N,?_⟩
  intro M x
  have z : SectionOn p M := inside M (fun i => by exact_mod_cast j.trans (x.1 i))
  have d := mul_pos q (fraction_pos ha)
  have i := covers M (x.2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ v.le y 3) d.le))
  exact ⟨i,fun s _ l => m M x z n ⟨T,t,y.trans f,h₁,h₂⟩ l s⟩

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation

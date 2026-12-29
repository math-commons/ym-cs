import OrbitWindow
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

/-- At one cutoff and depth, one compatible family works simultaneously
for all admissible physical volumes. -/
def SharedReturn (p : Setup l τ k) (γ D b V : ℝ) :=
  ∀ a : ℝ, 0 < a → ∃ j : ℝ, 0 < j ∧
    ∀ᶠ F : ℝ in atTop, CenterWindow p γ D a j F ∧
      ∀ M : Shape, WindowSize a (V*fraction a) F M →
        SectionOn p M ∧ ∀ n, Succeeds p γ D F n M (b*fraction a*F)

def CommonPeriod (p : Setup l τ k) (γ D V : ℝ) :=
  (∃ σ T, 0 < σ ∧ ∀ F, p.B ≤ F → ∀ n, CoherentAt p γ D σ T F n) ∧
  ∃ b : ℝ, 0 < b ∧ SharedReturn p γ D b V

lemma shared (hl : 32 ≤ l.val) (ht : 0 < τ)
    (budget : FoldBudget l k p.t p.c (rateOut p.s₂) γ D K μ)
    {K' : ℝ} (q : ReadyAlong p (p.dataAt γ D) m D' C E K') (inside : Inner p m₀) :
    ∃ V : ℝ, 0 < V ∧ CommonPeriod p γ D V := by
  obtain ⟨an,σ,T,W,d,L,hσ,hW,hd,w,h⟩ := usable hl ht budget q
  have i := fun F f n => coherent w q.2.1 budget hσ (F := F) f n
  let b := min (σ/16) (d/64)
  have z : 0 < b := by unfold b; positivity
  have t : 16*b ≤ σ := by linarith only [show b ≤ σ/16 from min_le_left _ _]
  have v : 64*b ≤ d := by linarith only [show b ≤ d/64 from min_le_right _ _]
  obtain ⟨V,f,x,y⟩ := ledger_radius hW z L
  have u := h.periodic an i z t v f x y
  refine ⟨V,f,⟨σ,T,hσ,i⟩,b,z,?_⟩
  intro a ha
  obtain ⟨j,bj,e⟩ := center_window (by omega) ht budget ha
  refine ⟨j,bj,?_⟩
  filter_upwards [u _ ha,e,higher m₀ ha] with F h₁ h₂ mm
  refine ⟨h₂,?_⟩
  intro M g
  have z : SectionOn p M := inside M (fun i => by exact_mod_cast mm.trans (g.1 i))
  exact ⟨z,h₁ M g z⟩

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation

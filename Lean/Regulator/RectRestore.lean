import RectDiscard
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

/-- The unrestricted and retained laws are from the same path, with all
signed errors relative to the input trace. -/
def Restored (p : Setup l τ k) (Q : ℕ → (ℕ → Level) → Prop)
    (M : Shape) (F : ℝ) (n : ℕ) (A R d : ℝ) :=
  ∃ (z : ℕ → Level) (u : Ledger z) (I J : Laws (z n).grid) (T : Profile (z n).grid)
    (plan : Schedule (Recorded p.t p.c p.b k u) p.s₁ p.s₂ p.R p.K p.t p.c τ
      (fun _ => p.ε) (z 0).grid (z 0).coupling k n (z n) I J T),
    (z n).grid = M ∧ (z n).coupling = F ∧
    (z 0).grid = inputGrid l n M ∧ (z 0).coupling = F*l.val^n ∧
    (∀ i ≤ n, (z i).coupling = F*l.val^(n-i)) ∧ Sharp l u p.C₂ p.C₃ n ∧
    Schedule.every (Energy p.C₃ p.r p.t p.s₂.r) plan ∧
    OnLedger (z n) u k n I J ∧ Q n z ∧ u.Balanced p.s₂ p.t p.L p.T n ∧
    I.trace = Z (inputGrid l n M) (F*l.val^n) k ∧
    relativeMass l k M F n (I.sub J).mass ≤ exp (-(d/8*F)) ∧
    relativeMass l k M F n J.mass ≤ exp (p.base + A*(count M/F^3) + R*(count M/F^3)*F) ∧
    Comparison.Saved (source l k M F n) J (d*F) ∧ I.Accurate J (d/32*F) ∧
    relativeMass l k M F n J.mass ≤ exp (d/16*F) ∧
    J.live 1 ∧ Schedule.admits p.r₀ p.r₀ plan ∧
    Forest.BallPair J F p.C p.c₀ p.t₀ ∧
    ∀ f : Test (z n).grid, f.rare (original z k) I (d*F) →
      relativeMass l k M F n (f.variation J) ≤ exp (-(d/8*F))

def UniformReturn (p : Setup l τ k) (Q : ℕ → (ℕ → Level) → Prop) (R V d : ℝ) :=
  ∀ a : ℝ, 0 < a → ∃ A : ℝ, 0 ≤ A ∧
    ∀ᶠ F : ℝ in atTop, ∀ M, WindowSize a V F M → ∀ n, Restored p Q M F n A R d

lemma Restored.stopped {R : ℝ} (u : Restored p Q M F n A R d) :
    ∃ x y, Stopped p M F n x y ∧ relativeMass l k M F n y ≤
      exp (p.base + A*(count M/F^3) + R*(count M/F^3)*F) := by
  obtain ⟨z,v,I,J,T,plan,m₁,e,i,j,b,h,en,live,_,_,_,_,sm,_⟩ := u
  exact ⟨_,_,⟨z,v,I,J,T,plan,m₁,e,i,j,b,h,en,live,rfl,rfl⟩,sm⟩

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation

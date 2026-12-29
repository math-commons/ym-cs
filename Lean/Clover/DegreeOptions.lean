import DegreeRecord
/-!
# Three one-shape options using linear degree
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.PureGuard
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.Level.Noise
variable {l : ℕ+} {M : Shape} {τ β r q a u s p α K t δ w : ℝ}
  {W : Comparison.Window l M} {A : Field (fine l M) → ℝ}
  {V : Field M} {U : Field (fine l M)}
  {Z : Form (Slice.bare l M τ A V U)}
open Slice.Continuation.Combined.Axial Smoothing.MatrixData
variable {h b ε η : ℝ} {n d : ℕ}
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.WilsonLoop.Time.Step YMCS.Marked.FiniteLevel.Depth
open YMCS.Contour YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Positive
open scoped ENNReal
variable {P : Plan l 1} {m : ℕ} {k : ℤ} {I : Laws M}
variable {X : ℕ → Record} {C : Schur.Cov M} {A₀ : Field M → ℝ} {G : Dens M}
variable {D θ σ : ℝ} {K₀ j : ℕ} {g : Grid D θ K₀ l.val} {R : Shape3}
variable {i : ℕ} {x y : Record}
variable {b₀ : ℕ} {z v : ℝ}

namespace Probe
variable {S K B : ℝ}

namespace Replica
open scoped ComplexConjugate
variable {V₁ V₂ : Field M} {N : ℕ} {g₁ g₂ : SU}

namespace LinearDegree
open SiteCut.Paired
variable {w x₁ y₁ : ℝ} {m : ℕ}

structure ReadyFor (g : Grid D θ K₀ l.val) (R : Shape3) (σ : ℝ) : Prop where
  grid : GridReady g R σ
  costs : Replica.Priced g R σ

lemma uniform (l : ℕ+) (hd : 0 < D) (ht : 0 < θ) (hσ : 0 < σ) :
    ∀ᶠ k : ℕ in atTop, ∀ (g : Grid D θ k l.val) (R : Shape3), faces R ≤ 648 →
      ReadyFor g R σ := by
  filter_upwards [fits l hd ht hσ,Replica.priced l hd ht hσ] with k a b
  exact fun g R p => ⟨a g R p,b g R p⟩

def Options (l : ℕ+) (g : Grid D θ K₀ l.val) (R : Shape3) (σ : ℝ) (n : ℕ) :=
  let b := betaAt g.scheme 0
  let s := speed g σ
  let m := order b s
  let M := site g.scheme R 0
  Test l g R σ n ∨ Signal.Increment m s l K₀ n b M ∨ Signal.Budget m s l K₀ n b M

theorem suffices_at (a : ReadyFor g R σ) (t : Options l g R σ n) :
    Test l g R σ n := by
  obtain ⟨r,hr,h⟩ := a.costs.fee
  have p := a.costs.large
  rcases t with h₁|h₁|h₁
  · exact h₁
  · exact Signal.of_peak a.costs.even a.grid.pos.le (by linarith only [p])
      (Signal.increment p hr h h₁)
  exact Signal.of_budget a.costs.even h₁

#print axioms uniform
#print axioms suffices_at

end LinearDegree

end Replica

end Probe
end YMCS.Level.PureGuard


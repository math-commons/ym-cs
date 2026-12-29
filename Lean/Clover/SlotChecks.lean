import SlotOne
/-!
# Sufficient one-copy tests on the actual uncut history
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

namespace Compressed
variable {b₁ : Fin N → Fin 5}

variable {L : Shape} {T : Field L → Field M}
open Signal

open SiteCut SiteCut.Paired.Axes
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial

def Local (N : ℕ) (S : ℝ) (l : ℕ+) (k : ℤ) (n : ℕ) (β : ℝ) (M : Shape) :=
  ∀ j, j < n → before N l k n β M (j+1) ≤ ceiling S l k n β M →
    One N S (predicted l (Axes.project l M j)) (Axes.project l M (j+1))
      (stage l k n β M (j+1))

def Check (l : ℕ+) (g : Grid D θ K₀ l.val) (R : Shape3) (σ : ℝ) (n : ℕ) :=
  let b := betaAt g.scheme 0
  let s := speed g σ
  let m := LinearDegree.order b s
  let M := site g.scheme R 0
  Single m s (exactLaw l g.scheme R K₀ 0 n) ∨ Passing m s l K₀ n b M ∨ Local m s l K₀ n b M

theorem of_check (h : Frame g R σ) (t : Check l g R σ n) :
    LinearDegree.Test l g R σ n := by
  have a := h.priced.costs.large
  rcases t with u|u
  · exact of_single h.small (by linarith only [a]) u
  obtain ⟨r,hr,p⟩ := h.priced.costs.fee
  apply no_alarm h.small a h.priced.grid.pos.le hr p h.priced.costs.even
  rcases u with u|u
  · exact u
  exact Or.inl fun j s y => one h.small (u j y s)

#print axioms of_check

end Compressed

end LinearDegree

end Replica

end Probe
end YMCS.Level.PureGuard


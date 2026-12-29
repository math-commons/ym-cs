import SlotProbe
/-!
# One closed observable at the end or one closed circuit change per step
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

namespace Based
open YMCS.LatticePaths
variable {U : Field L → Field M} {J : Laws L}

def LoopTest (l : ℕ+) (g : Grid D θ K₀ l.val) (R : Shape3) (σ : ℝ) (n : ℕ) :=
  let b := betaAt g.scheme 0
  let s := speed g σ
  let m := LinearDegree.order b s
  let M := site g.scheme R 0
  Direct m s (exactLaw l g.scheme R K₀ 0 n) ∨
    ∀ j, j < n → before m l K₀ n b M (j+1) ≤ ceiling s l K₀ n b M →
    Circuit m s (predicted l (Axes.project l M j)) (Axes.project l M (j+1))
      (stage l K₀ n b M (j+1))

theorem implication (e : LoopTest l g R σ n) : Check l g R σ n := by
  let β := betaAt g.scheme 0
  let M := site g.scheme R 0
  rcases e with e|e
  · exact Or.inl (direct (physical _ _ _ _ _) e)
  refine Or.inr (Or.inr (fun j a b => ?_))
  have h : Slice.Admitted (stage l (K₀:ℤ) n β M (j+1)).a :=
    physical _ _ _ _ _
  exact circuit h (both_paths l M j) (e j a b)

#print axioms implication

end Based

end Compressed

end LinearDegree

end Replica

end Probe
end YMCS.Level.PureGuard


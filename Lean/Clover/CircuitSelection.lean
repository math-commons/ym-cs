import CircuitParity
/-!
# Exact vanishing for every unbalanced word, independent of the signed law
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

lemma erased (p : Index M N) (u : ¬Balanced p) (T U : Field L → Field M) (J : Laws L) :
    reading U T J p = 0 := by
  simp only [reading,zero p u,zero_mul,integral_zero]

theorem direct_of_balanced
    (e : ∀ p : Index M N, Balanced p → ‖reading id id I p‖ ≤ exp (S/16)*‖I.trace‖) :
    Direct N S I := by
  intro p
  by_cases v : Balanced p
  · exact e p v
  rw [erased _ v,norm_zero]
  positivity

theorem circuit_of_balanced
    (u : ∀ p : Index M N, Balanced p →
      ∀ (A : Finset (Links M)) (e : Links M), e ∉ A →
      ‖reading U (blend (insert e A) T U) J p - reading U (blend A T U) J p‖ ≤
        exp (S/64)*‖J.trace‖) : Circuit N S T U J := by
  intro p A e v
  by_cases a : Balanced p
  · exact u p a _ _ v
  rw [erased _ a,erased _ a,sub_zero,norm_zero]
  positivity

#print axioms direct_of_balanced
#print axioms circuit_of_balanced

end Based

end Compressed

end LinearDegree

end Replica

end Probe
end YMCS.Level.PureGuard


import SlotAction
/-!
# Gauge symmetry of the exact signed law and all partial replacements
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

lemma physical (l : ℕ+) (k : ℤ) (n : ℕ) (β : ℝ) (M : Shape) :
    Slice.Admitted (RegularCover.observed l 1 k n β M).a := by
  induction n generalizing M β with
  | zero =>
    exact ⟨(density_continuous β k).measurable,density_integrable β k,
      fun g V => density_rotated g V β k⟩
  | succ n ih =>
    simp only [RegularCover.observed,Laws.out,Comparison.Cut.signed_eq]
    exact (ih _ _).closed (le_max_right _ _)

lemma blend_meas (h : Lifts T U) (A : Finset (Links M)) :
    Measurable (blend A T U) := by
  apply measurable_pi_lambda
  intro e
  simp only [blend]
  split
  · exact (measurable_pi_apply e).comp h.1
  exact (measurable_pi_apply e).comp h.2.1

theorem hybrid (h : Lifts T U) (A : Finset (Links M)) : Lifts (blend A T U) U := by
  refine ⟨blend_meas h A,h.2.1,fun g => ?_⟩
  obtain ⟨f,a,b⟩ := h.2.2 g
  refine ⟨f,fun V => ?_,b⟩
  funext e
  simp only [blend,a,b,Torus.rotate]
  split <;> rfl

#print axioms physical
#print axioms hybrid

end Based

end Compressed

end LinearDegree

end Replica

end Probe
end YMCS.Level.PureGuard


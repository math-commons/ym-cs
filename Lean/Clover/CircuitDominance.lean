import CircuitMarginal
/-!
# One conditional variation bound controls every scalar probe simultaneously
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

lemma radius_cont (N : ℕ) (e : Links M) :
    Continuous fun q : Field M × Field M => radius N e q.1 q.2 := by
  have a : Continuous (fun q : Field M × Field M => q.1 e*(q.2 e)⁻¹) :=
    ((continuous_apply e).comp continuous_fst).mul ((continuous_apply e).comp continuous_snd).inv
  exact continuous_const.min (Real.continuous_sqrt.comp
    (continuous_const.mul (defect_continuous.comp a)))

lemma radius_bound (N : ℕ) (e : Links M) (X Y : Field M) : ‖radius N e X Y‖ ≤ 2 := by
  rw [Real.norm_of_nonneg (by unfold radius; positivity)]
  exact min_le_left _ _

theorem dominate (p : Index M N) (t : Measurable T) (u : Measurable U) (J : Laws L)
    (e : Links M) (same : ∀ x f, f ≠ e → T x f = U x f) :
    ‖value T J p-value U J p‖ ≤ marginal N e T U J := by
  let F := partialMean (prior L) (recordPair T U) J.a
  have i : Integrable F (prior L) := partial_int
  have m : Measurable (recordPair T U) := t.prodMk u
  have a : Integrable (fun x => contrast p (recordPair T U x)*F x) (prior L) :=
    i.bdd_mul ((contrast_cont p).measurable.comp m).aestronglyMeasurable
      (Eventually.of_forall fun _ => contrast_norm _ _)
  have b : Integrable (fun x => radius N e (T x) (U x)*‖F x‖) (prior L) :=
    i.norm.bdd_mul ((radius_cont N e).measurable.comp m).aestronglyMeasurable
      (Eventually.of_forall fun _ => radius_bound _ _ _ _)
  rw [value_diff p t u]
  refine (norm_integral_le_integral_norm _).trans (integral_mono a.norm b fun x => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (contrast_radius p _ _ e (same x)) (norm_nonneg _)

#print axioms dominate

end Based

end Compressed

end LinearDegree

end Replica

end Probe
end YMCS.Level.PureGuard


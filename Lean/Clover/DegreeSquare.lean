import DegreeDual
/-!
# Recover the full variation from the degree test and the previous variation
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

lemma rms (I : Laws M) (h : Integrable (fun V => ‖I.a V‖^2) (prior M)) :
    I.mass^2 ≤ ∫ V, ‖I.a V‖^2 ∂prior M := by
  have a (V : Field M) : 2*I.mass*‖I.a V‖ ≤ I.mass^2 + ‖I.a V‖^2 := by
    nlinarith only [sq_nonneg (I.mass-‖I.a V‖)]
  have w := integral_mono (I.ia.norm.const_mul (2*I.mass)) ((integrable_const _).add h) a
  simp only [Pi.add_apply,integral_const_mul] at w
  rw [integral_add (integrable_const _) h,integral_const,probReal_univ,one_smul] at w
  change 2*I.mass*I.mass ≤ _ at w
  linarith only [w]

theorem square {J : Laws (fine l M)} (h : Fits M β S) (p : 0 ≤ β)
    (e : TestAt (order β S) S (J.out (Cut.whole l M) p)) :
    let F := J.out (Cut.whole l M) p
    F.mass^2 ≤ exp (3*S/8) * penalty S F * J.mass := by
  intro F
  have j := int_joint J F p
  have v : Integrable (fun V => ‖F.a V‖^2) (prior M) := by
    have a : Integrable (fun V => ∫ U, joint J F β U V ∂prior (fine l M)) (prior M) :=
      j.integral_prod_right
    have t := a.norm
    simpa only [F,dual J p,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)] using t
  refine (rms F v).trans ?_
  have r (U : Field (fine l M)) :
      ‖∫ V, joint J F β U V ∂prior M‖ ≤ exp (3*S/8) * penalty S F * ‖J.a U‖ := by
    simp only [joint,integral_mul_const,norm_mul,RCLike.norm_conj]
    exact mul_le_mul_of_nonneg_right (convolved h e U) (norm_nonneg _)
  have b : Integrable (fun U => ∫ V, joint J F β U V ∂prior M) (prior (fine l M)) :=
    j.integral_prod_left
  have a := (norm_integral_le_integral_norm _).trans
    (integral_mono b.norm (J.ia.norm.const_mul _) r)
  rw [integral_integral_swap j,integral_const_mul] at a
  simp only [F,dual J p,integral_complex_ofReal,Complex.norm_real] at a
  exact (le_abs_self _).trans a

#print axioms square

end LinearDegree

end Replica

end Probe
end YMCS.Level.PureGuard


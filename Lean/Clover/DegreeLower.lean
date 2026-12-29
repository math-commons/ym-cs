import DegreeAverage
/-!
# All degrees on all links at the price of a single overlap volume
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

theorem moments (q : Equipped M β S) (h : N ≤ degree β) (e : TestAt N S I)
    (p : Degrees M N) (W : Field M) :
    ‖∫ V, (lower p V W:ℂ)*I.a V ∂prior M‖ ≤ exp (S/4)*‖I.trace‖ := by
  have j := both_int p W I
  have v (V : Field M) :
      (∫ Y, both p W (V,Y) * I.a V ∂prior M) =
        (price p:ℂ) * ((lower p V W:ℂ)*I.a V) := by
    simp only [both,Complex.ofReal_mul,integral_mul_const,integral_const_mul,
      integral_complex_ofReal,price_eq]
    ring
  have t : ‖∫ Y, ∫ V, both p W (V,Y)*I.a V ∂prior M ∂prior M‖ ≤ exp (S/8) * ‖I.trace‖ := by
    refine (norm_integral_le_integral_norm _).trans ?_
    have u : Integrable (fun Y => ‖∫ V, both p W (V,Y)*I.a V ∂prior M‖) (prior M) :=
      j.integral_prod_right.norm
    simpa only [integral_const,probReal_univ,one_smul] using
      integral_mono u (integrable_const _) (fun Y => padded e p W Y)
  rw [← integral_integral_swap j] at t
  simp only [v,integral_const_mul,norm_mul,Complex.norm_real] at t
  have m₀ := price_low q h p
  rw [Real.norm_of_nonneg ((exp_pos _).le.trans m₀)] at t
  apply le_of_mul_le_mul_left _ (exp_pos (-(S/8)))
  rw [← mul_assoc,← exp_add,show -(S/8)+S/4=S/8 by ring]
  exact (mul_le_mul_of_nonneg_right m₀ (norm_nonneg _)).trans t

#print axioms moments

end LinearDegree

end Replica

end Probe
end YMCS.Level.PureGuard


import DegreeProduct
/-!
# The truncated observable costs no more than the largest lower moment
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

lemma monomial (I : Laws M) (p : Degrees M N) (W : Field M) :
    Integrable (fun V => (lower p V W:ℂ)*I.a V) (prior M) := by
  apply I.ia.bdd_mul (c:=1) (Complex.continuous_ofReal.comp (lower_cont p W)).aestronglyMeasurable
  exact Eventually.of_forall fun V => by
    rw [Function.comp_apply,Complex.norm_real,Real.norm_of_nonneg (lower_unit _ _ _).1]
    exact (lower_unit _ _ _).2

lemma combine (I : Laws M) (β : ℝ) (N : ℕ) (W V : Field M) :
    (approx β N V W:ℂ)*I.a V =
      ∑ p : Degrees M N, (mix β p:ℂ)*((lower p V W:ℂ)*I.a V) := by
  simp only [mixed,Complex.ofReal_sum,Complex.ofReal_mul,sum_mul,mul_assoc]

lemma combo_int (I : Laws M) (β : ℝ) (N : ℕ) (W : Field M) :
    Integrable (fun V => (approx β N V W:ℂ)*I.a V) (prior M) := by
  simp only [combine]
  exact integrable_finsetSum _ fun p _ => (monomial I p W).const_mul _

theorem read_bound (q : Equipped M β S) (h : N ≤ degree β) (e : TestAt N S I)
    (W : Field M) :
    ‖∫ V, (approx β N V W:ℂ)*I.a V ∂prior M‖ ≤ exp (S/4)*‖I.trace‖ := by
  simp only [combine]
  rw [integral_finsetSum _ (fun p _ => (monomial I p W).const_mul _)]
  simp only [integral_const_mul]
  refine (norm_sum_le _ _).trans ?_
  have t := mul_le_of_le_one_left (show 0 ≤ exp (S/4)*‖I.trace‖ by positivity)
    (mix_sum q.pos.le N M)
  rw [sum_mul] at t
  refine (sum_le_sum ?_).trans t
  intro p _
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (mix_pos q.pos.le p)]
  exact mul_le_mul_of_nonneg_left (moments q h e p W) (mix_pos q.pos.le _)

#print axioms read_bound

end LinearDegree

end Replica

end Probe
end YMCS.Level.PureGuard


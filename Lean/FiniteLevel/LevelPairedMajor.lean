import LevelPureCommon
import UniformPlaquettes
/-!
# Domination of every cut transition by an unrestricted conjugate pair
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
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.WilsonLoop.Time.Step YMCS.Marked.FiniteLevel.Depth
open YMCS.Contour YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Positive
open scoped ENNReal

open SiteCut (Place)
variable {l : ℕ+} {M : Shape} {β r q a s p α t δ w : ℝ}
variable {P : Plan l 1} {m n : ℕ} {k : ℕ} {D θ σ : ℝ} {g : Grid D θ k l.val} {R : Shape3} {d b : ℝ}
  {C : Schur.Cov M} {A₀ : Field M → ℝ} {G : Dens M} {I : Laws M}

def Major (I J : Laws M) := ∀ U, ‖I.a U‖ ≤ J.p U

theorem start_major (k : ℕ) (M : Shape) (β : ℝ) :
    Major (Laws.start M β (↑(2*k:ℕ))) (Laws.start M β k) :=
  fun U => (even_norm k β U).le

theorem Major.step {I J : Laws (fine l M)} (h : Major I J)
    (c : Cut l M) (ht : 0 ≤ t) :
    Major (I.out c ht) (J.out (Cut.whole l M) ht) := by
  intro V
  refine (norm_integral_le_integral_norm _).trans ?_
  refine integral_mono (c.fiber ht I.ia V).norm ((Cut.whole l M).fiber ht J.ip V) ?_
  intro U
  dsimp only
  rw [norm_smul,Real.norm_of_nonneg (c.nn t U V),smul_eq_mul]
  apply mul_le_mul _ (h U) (norm_nonneg _) ((Cut.whole l M).nn t U V)
  simp only [Cut.K,Cut.whole,mul_one]
  exact mul_le_of_le_one_right (Cut.kernel_nn t U V) (c.hi U V)

theorem History.major (h : History P a δ p w s r (↑(2*k:ℕ)) n M β C A₀ G I b d) :
    Major I (observed l 1 k n β M) := by
  induction h with
  | bare N hb route => exact start_major _ _ _
  | @step N β C A n G F I b d old B route E W core fiber fit guard hb ih =>
    have z : (l.val:ℝ) * (β/l.val) = β := mul_div_cancel₀ β (by exact_mod_cast l.ne_zero)
    rw [observed,z]
    simpa only [div_one,max_eq_left hb.le] using ih.step W.cut hb.le

#print axioms start_major
#print axioms Major.step
#print axioms History.major

end YMCS.Level.PureGuard

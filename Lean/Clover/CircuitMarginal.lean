import CircuitCondition
/-!
# An observable-independent bound using only the marginal of the two readings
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

def recordPair (T U : Field L → Field M) := fun x => (T x,U x)

def radius (N : ℕ) (e : Links M) (X Y : Field M) :=
  min 2 (√((N:ℝ)*defect (X e*(Y e)⁻¹)))

def marginal (N : ℕ) (e : Links M) (T U : Field L → Field M) (J : Laws L) :=
  ∫ x, radius N e (T x) (U x) * ‖partialMean (prior L) (recordPair T U) J.a x‖ ∂prior L

def contrast (p : Index M N) (q : Field M × Field M) : ℂ :=
  (word p q.1:ℂ) - (word p q.2:ℂ)

lemma contrast_cont (p : Index M N) : Continuous (contrast p) :=
  ((Complex.continuous_ofReal.comp (word_cont p)).comp continuous_fst).sub
    ((Complex.continuous_ofReal.comp (word_cont p)).comp continuous_snd)

lemma contrast_norm (p : Index M N) (q : Field M × Field M) : ‖contrast p q‖ ≤ 2 :=
  (norm_sub_le _ _).trans (by linarith only [unit_word p q.1,unit_word p q.2])

lemma contrast_radius (p : Index M N) (X Y : Field M) (e : Links M)
    (h : ∀ f, f ≠ e → X f = Y f) : ‖contrast p (X,Y)‖ ≤ radius N e X Y := by
  refine le_min (contrast_norm _ _) ?_
  rw [contrast,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact word_modulus p X Y e h

lemma value_diff (p : Index M N) (t : Measurable T) (u : Measurable U) (J : Laws L) :
    value T J p-value U J p =
      ∫ x, contrast p (recordPair T U x) * partialMean (prior L) (recordPair T U) J.a x ∂prior L := by
  have c (x) : contrast p (recordPair T U x)*J.a x =
      (word p (T x):ℂ)*J.a x - (word p (U x):ℂ)*J.a x := by rw [contrast,sub_mul]; rfl
  have i : Integrable (fun x => contrast p (recordPair T U x)*J.a x) (prior L) := by
    simp only [c]
    exact (test_int t J p).sub (test_int u J p)
  have m : Measurable (recordPair T U) := t.prodMk u
  rw [← conditional m (contrast_cont p).measurable J.ia i,value,value,
    ← integral_sub (test_int t J p) (test_int u J p)]
  simp only [c]

#print axioms value_diff
#print axioms contrast_radius

end Based

end Compressed

end LinearDegree

end Replica

end Probe
end YMCS.Level.PureGuard


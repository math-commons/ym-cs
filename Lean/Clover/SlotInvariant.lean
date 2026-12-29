import SlotAverage
/-!
# Equality of the open and invariant readings under the exact law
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

def averaged (T : Field L → Field M) (J : Laws L) (p : Index M N) :=
  ∫ V, mean p (T V) * J.a V ∂prior L

lemma carried (h : Lifts T U) (a : Slice.Admitted J.a) (p : Index M N) (g : Frames M) :
    (∫ V, (word p (Torus.rotate g (T V)):ℂ)*J.a V ∂prior L) = value T J p := by
  obtain ⟨f,q,_⟩ := h.2.2 g
  have e := Momentum.rearranged (Slice.rotations f) (test_int h.1 J p)
  simpa only [q,a.inv,value] using e

lemma joint (h : Measurable T) (J : Laws L) (p : Index M N) :
    Integrable (Function.uncurry fun V g => (word p (Torus.rotate g (T V)):ℂ)*J.a V)
      ((prior L).prod (Slice.law (Site M))) := by
  have e : Measurable (fun q : Field L × Frames M => Torus.rotate q.2 (T q.1)) :=
    measurable_pi_lambda _ fun i =>
      (((measurable_pi_apply i.1).comp measurable_snd).mul
        ((measurable_pi_apply i).comp (h.comp measurable_fst))).mul
        ((measurable_pi_apply (Torus.step i.1 i.2)).comp measurable_snd).inv
  exact (J.ia.comp_fst (Slice.law (Site M))).bdd_mul
    ((Complex.continuous_ofReal.comp (word_cont p)).measurable.comp e).aestronglyMeasurable
    (Eventually.of_forall fun _ => unit_word _ _)

theorem equal (h : Lifts T U) (a : Slice.Admitted J.a) (p : Index M N) :
    averaged T J p = value T J p := by
  simp only [averaged,mean,← integral_mul_const]
  rw [integral_integral_swap (joint h.1 J p)]
  simp only [carried h a,integral_const,probReal_univ,one_smul]

#print axioms equal

end Based

end Compressed

end LinearDegree

end Replica

end Probe
end YMCS.Level.PureGuard

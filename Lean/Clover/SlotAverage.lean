import SlotSymmetry
/-!
# Project the bounded scalar atom onto the invariant subspace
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

def mean (p : Index M N) (V : Field M) : ℂ :=
  ∫ g : Frames M, (word p (Torus.rotate g V):ℂ) ∂Slice.law (Site M)

lemma continuous_rotate : Continuous (Function.uncurry (Torus.rotate (N:=M))) := by
  apply continuous_pi
  rintro ⟨x,i⟩
  exact (((continuous_apply x).comp continuous_fst).mul
    ((continuous_apply (x,i)).comp continuous_snd)).mul
      ((continuous_apply (Torus.step x i)).comp continuous_fst).inv

lemma rotate_cont (V : Field M) : Continuous fun g => Torus.rotate g V :=
  continuous_pi fun e => ((continuous_apply e.1).mul continuous_const).mul
    (continuous_apply (Torus.step e.1 e.2)).inv

lemma invariant (p : Index M N) (V : Field M) (h : Frames M) :
    mean p (Torus.rotate h V) = mean p V := by
  have a : MeasurePreserving (fun g : Frames M => g*h) (Slice.law (Site M)) (Slice.law (Site M)) := by
    simpa only [one_mul] using (Slice.fixed_frame (1 : Frames M) h)
  have c : Continuous fun g => (word p (Torus.rotate g V):ℂ) :=
    (Complex.continuous_ofReal.comp (word_cont p)).comp (rotate_cont V)
  have y (g : Frames M) : Torus.rotate g (Torus.rotate h V) = Torus.rotate (g*h) V := by
    funext e
    simp [Torus.rotate,mul_assoc]
  simp only [mean,y]
  exact Momentum.rearranged a (c.integrable_of_hasCompactSupport (.of_compactSpace _))

lemma mean_bound (p : Index M N) (V : Field M) : ‖mean p V‖ ≤ 1 := by
  have c : Continuous fun g => (word p (Torus.rotate g V):ℂ) :=
    (Complex.continuous_ofReal.comp (word_cont p)).comp (rotate_cont V)
  have h := c.integrable_of_hasCompactSupport (μ:=Slice.law (Site M)) (.of_compactSpace _)
  refine (norm_integral_le_integral_norm _).trans ?_
  simpa only [integral_const,probReal_univ,one_smul] using
    integral_mono h.norm (integrable_const (1:ℝ)) (fun _ => unit_word _ _)

#print axioms invariant
#print axioms mean_bound

end Based

end Compressed

end LinearDegree

end Replica

end Probe
end YMCS.Level.PureGuard

import ReplicaCopies
/-!
# Clipped polynomial smoothing and its physical translates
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

def clipped (M : Shape) (w : ℝ) (N : ℕ) :=
  (localHaar M w).withDensity (fun g => ENNReal.ofReal (overlap N g))

lemma clip_le (M : Shape) (w : ℝ) (N : ℕ) :
    clipped M w N ≤ localHaar M w := by
  refine (withDensity_mono (g:=1) ?_).trans_eq withDensity_one
  refine Eventually.of_forall fun g => ?_
  exact ENNReal.ofReal_le_one.mpr (overlap_unit _ g).2

instance (M : Shape) (w : ℝ) (N : ℕ) : IsFiniteMeasure (clipped M w N) :=
  isFiniteMeasure_of_le _ (clip_le M w N)

lemma weighted {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Field M → E) (w : ℝ) (N : ℕ) :
    (∫ g, f g ∂clipped M w N) = ∫ g in box M w, overlap N g • f g ∂prior M := by
  rw [clipped,integral_withDensity_eq_integral_toReal_smul
    (overlap_cont _ _).measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [localHaar,ENNReal.toReal_ofReal (overlap_unit _ _).1]

lemma total (M : Shape) (w : ℝ) (N : ℕ) :
    (clipped M w N).real Set.univ = ∫ g in box M w, overlap N g ∂prior M := by
  simpa only [integral_const,smul_eq_mul,mul_one] using
    weighted (M:=M) (fun _ => (1:ℝ)) w N

lemma invariant (x y g : Field M) (N : ℕ) :
    overlap N (x*g*y*(x*y)⁻¹) = overlap N g := by
  simp only [mul_inv_rev,mul_assoc, mul_inv_cancel_left]
  simp only [overlap,soft,Pi.mul_apply,Pi.inv_apply,← mul_assoc,same_defect]

lemma translate (x y : Field M) (I : Laws M) (w : ℝ) (N : ℕ) :
    (∫ g, I.a (x*g*y) ∂clipped M w N) =
      ∫ V in hits (x*y) w, (overlap N (V*(x*y)⁻¹):ℂ)*I.a V ∂prior M := by
  rw [← local_integral x y (fun V => (overlap N (V*(x*y)⁻¹):ℂ)*I.a V),weighted]
  simp only [invariant,localHaar,Complex.real_smul]

#print axioms total
#print axioms translate

end Replica

end Probe
end YMCS.Level.PureGuard


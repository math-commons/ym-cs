import ReplicaEnergy
/-!
# Identity with the two independent integrals including the determinant phase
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

def pairing (N : ℕ) (I : Laws M) :=
  ∫ W, (∫ V, (overlap N (V*W⁻¹):ℂ)*I.a V ∂prior M) * conj (I.a W) ∂prior M

theorem pairing_eq (N : ℕ) (I : Laws M) : pairing N I = (energy N I:ℂ) := by
  have e (W : Field M) : centred N I W * conj (I.a W) =
      ∑ t : Label M N, amplitude I t * conj ((tag t W:ℂ)*I.a W) := by
    rw [centred_eq,sum_mul]
    simp only [map_mul,Complex.conj_ofReal,mul_assoc]
  change (∫ W, centred N I W * conj (I.a W) ∂prior M) = _
  simp only [e]
  have a (t : Label M N) : Integrable (fun W => conj ((tag t W:ℂ)*I.a W)) (prior M) :=
    (tag_int I t).mono (Complex.continuous_conj.comp_aestronglyMeasurable (tag_int I t).aestronglyMeasurable)
      (Eventually.of_forall fun W => by simp)
  rw [integral_finsetSum _ (fun t _ => (a t).const_mul _)]
  simp only [integral_const_mul,integral_conj,energy,Complex.ofReal_sum]
  refine sum_congr rfl fun t _ => ?_
  change amplitude I t * conj (amplitude I t) = _
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem pairing_pos (N : ℕ) (I : Laws M) :
    0 ≤ (pairing N I).re ∧ (pairing N I).im = 0 := by
  rw [pairing_eq, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨sum_nonneg fun _ _ => sq_nonneg _,rfl⟩

def TestAt (N : ℕ) (S : ℝ) (I : Laws M) :=
  (pairing N I).re ≤ exp (S/4) * ‖I.trace‖^2

theorem all_centres (h : TestAt N S I) (W : Field M) :
    ‖centred N I W‖ ≤ exp (S/8)*‖I.trace‖ := by
  rw [TestAt, pairing_eq, Complex.ofReal_re] at h
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, ← Real.exp_nat_mul, show ((2:ℕ):ℝ)*(S/8) = S/4 by push_cast; ring]
  exact (centre_bound _ _ _).trans h

#print axioms pairing_eq
#print axioms pairing_pos
#print axioms all_centres

end Replica

end Probe
end YMCS.Level.PureGuard

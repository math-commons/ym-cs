import SlotWords
/-!
# Preservation of the energy at every stage including the intermediate deterministic one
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

lemma expansion (e : Measurable T) (J : Laws L) (N : ℕ) (W : Field M) :
    (∫ V, (overlap N (T V*W⁻¹):ℂ)*J.a V ∂prior L) =
      ∑ p : Index M N, value T J p * (word p W:ℂ) := by
  have r (V : Field L) : (overlap N (T V*W⁻¹):ℂ)*J.a V =
      ∑ p : Index M N, ((word p (T V):ℂ)*J.a V)*(word p W:ℂ) := by
    rw [tensor, Complex.ofReal_sum, Finset.sum_mul]
    exact sum_congr rfl fun _ _ => by rw [Complex.ofReal_mul,mul_right_comm]
  simp only [r]
  rw [integral_finsetSum _ (fun p _ => (test_int e J p).mul_const _)]
  simp only [integral_mul_const,value]

theorem costs (e : Measurable T) (J : Laws L) (N : ℕ) :
    Signal.cost N T J = ∑ p : Index M N, ‖value T J p‖^2 := by
  apply Complex.ofReal_injective
  rw [← Signal.square e]
  have a (p : Index M N) : Integrable (fun W => conj ((word p (T W):ℂ)*J.a W)) (prior L) :=
    (test_int e J p).mono (Complex.continuous_conj.comp_aestronglyMeasurable
      (test_int e J p).aestronglyMeasurable) (Eventually.of_forall fun W => by simp)
  have q (W : Field L) : (∑ p : Index M N, value T J p * (word p (T W):ℂ)) * conj (J.a W) =
      ∑ p : Index M N, value T J p * conj ((word p (T W):ℂ)*J.a W) := by
    rw [sum_mul]
    simp only [map_mul,Complex.conj_ofReal,mul_assoc]
  simp only [Signal.pair,expansion e,q]
  rw [integral_finsetSum _ (fun p _ => (a p).const_mul _)]
  simp only [integral_const_mul,integral_conj,Complex.ofReal_sum]
  refine sum_congr rfl fun p _ => ?_
  change value T J p * conj (value T J p) = _
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]

#print axioms costs

end Compressed

end LinearDegree

end Replica

end Probe
end YMCS.Level.PureGuard

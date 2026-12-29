import SlotHistogram
/-!
# Every compressed reading is a product of norm-one bounded scalar tests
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

abbrev Index (M : Shape) (N : ℕ) := Links M → Counts N

def word (p : Index M N) (V : Field M) := ∏ e, atom (p e) (V e)

lemma word_cont (p : Index M N) : Continuous (word p) :=
  continuous_finsetProd _ fun e _ => (atom_cont (p e)).comp (continuous_apply e)

lemma unit_word (p : Index M N) (V : Field M) : ‖(word p V:ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real,Real.norm_eq_abs,word,Finset.abs_prod]
  exact prod_le_one (fun _ _ => abs_nonneg _) (fun _ _ => unit_atom _ _)

lemma rank (M : Shape) (N : ℕ) :
    Fintype.card (Index M N) = ((N+1)^5)^Fintype.card (Links M) := by
  simp [Index,Counts]

theorem tensor (V W : Field M) (N : ℕ) :
    overlap N (V*W⁻¹) = ∑ p : Index M N, word p V * word p W := by
  simp only [overlap,Pi.mul_apply,Pi.inv_apply,resolve]
  rw [Fintype.prod_sum (κ:=fun _ : Links M => Counts N)]
  simp only [word,prod_mul_distrib]

variable {L : Shape} {T : Field L → Field M}

def value (T : Field L → Field M) (J : Laws L) (p : Index M N) :=
  ∫ V, (word p (T V):ℂ)*J.a V ∂prior L

lemma test_int (e : Measurable T) (J : Laws L) (p : Index M N) :
    Integrable (fun V => (word p (T V):ℂ)*J.a V) (prior L) :=
  J.ia.bdd_mul ((Complex.continuous_ofReal.comp (word_cont p)).measurable.comp e).aestronglyMeasurable
    (Eventually.of_forall fun _ => unit_word _ _)

#print axioms rank
#print axioms tensor

end Compressed

end LinearDegree

end Replica

end Probe
end YMCS.Level.PureGuard

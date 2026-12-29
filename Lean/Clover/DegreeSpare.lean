import DegreeSplit
/-!
# The price of the unused slots is bounded by a single Haar integral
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

def spare (p : Degrees M N) (Z : Field M) := ∏ e, soft (Z e)^(N-(p e).val)
def price (p : Degrees M N) := ∫ Z, spare p Z ∂prior M

lemma spare_cont (p : Degrees M N) : Continuous (spare p) :=
  continuous_finsetProd _ fun e _ => (q_cont.comp (continuous_apply e)).pow (N-(p e).val)

lemma price_eq (p : Degrees M N) (V : Field M) :
    (∫ Y, fill p V Y ∂prior M) = price p := by
  have e (Y : Field M) : fill p V Y = spare p (Y*V⁻¹) := by
    refine prod_congr rfl fun i _ => ?_
    simp only [Pi.mul_apply,Pi.inv_apply,expand]
    exact congrArg (· ^ (N-(p i).val)) (sum_congr rfl fun _ _ => mul_comm _ _)
  have f : MeasurePreserving (fun Y => Y*V⁻¹) (prior M) (prior M) := by
    simpa only [one_mul] using (show MeasurePreserving (fun Y => 1*Y*V⁻¹)
      (prior M) (prior M) from Slice.fixed_frame _ _)
  simp only [e]
  exact Momentum.rearranged f (Signal.int_cont (spare_cont p))

lemma price_low (q : Equipped M β S) (h : N ≤ degree β) (p : Degrees M N) :
    exp (-(S/8)) ≤ price p := by
  have t := q.inner
  rw [Replica.total] at t
  have i := Signal.int_cont (overlap_cont M (degree β))
  refine (t.trans (setIntegral_le_integral i
    (Eventually.of_forall fun _ => (overlap_unit _ _).1))).trans
    (integral_mono i (Signal.int_cont (spare_cont p)) ?_)
  intro Z
  exact prod_le_prod (fun e _ => pow_nonneg (q_range _).1 _)
    (fun e _ => pow_le_pow_of_le_one (q_range _).1 (q_range _).2
      ((Nat.sub_le _ _).trans h))

#print axioms price_low

end LinearDegree

end Replica

end Probe
end YMCS.Level.PureGuard

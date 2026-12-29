import ReplicaBasis
/-!
# A finite real tensor embedding with an exact radial overlap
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

abbrev Label (M : Shape) (N : ℕ) := Links M → Fin N → Fin 5

def tag (b : Label M N) (V : Field M) : ℝ :=
  ∏ e, ∏ i, axis (V e) (b e i)
def overlap (N : ℕ) (V : Field M) : ℝ := ∏ e, soft (V e)^N

lemma tag_cont (b : Label M N) : Continuous (tag b) :=
  continuous_finsetProd _ fun e _ => continuous_finsetProd _ fun _ _ =>
    (axis_cont _).comp (continuous_apply e)

lemma overlap_cont (M : Shape) (N : ℕ) : Continuous (overlap (M:=M) N) :=
  continuous_finsetProd _ fun e _ => (q_cont.comp (continuous_apply e)).pow _

lemma overlap_unit (N : ℕ) (V : Field M) : overlap N V ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨prod_nonneg (fun _ _ => pow_nonneg (q_range _).1 _),?_⟩
  exact prod_le_one (fun _ _ => pow_nonneg (q_range _).1 _)
    (fun _ _ => pow_le_one₀ (q_range _).1 (q_range _).2)

theorem rank_one (x y : SU) (N : ℕ) :
    soft (x*y⁻¹)^N = ∑ t : Fin N → Fin 5,
      (∏ i, axis x (t i)) * (∏ i, axis y (t i)) := by
  rw [expand, show ∀ a : ℝ, a^N = ∏ _ : Fin N, a by simp]
  rw [Fintype.prod_sum (κ:=fun _ : Fin N => Fin 5)]
  simp only [prod_mul_distrib]

theorem resolution (N : ℕ) (V W : Field M) :
    overlap N (V*W⁻¹) = ∑ b : Label M N, tag b V * tag b W := by
  simp only [overlap,Pi.mul_apply,Pi.inv_apply,rank_one]
  rw [Fintype.prod_sum (κ:=fun _ : Links M => Fin N → Fin 5)]
  simp only [prod_mul_distrib,tag]

lemma norm_tag (N : ℕ) (V : Field M) : ∑ b : Label M N, (tag b V)^2 = 1 := by
  simpa [sq,overlap,q_one] using (resolution N V V).symm

#print axioms resolution
#print axioms norm_tag

end Replica

end Probe
end YMCS.Level.PureGuard

import ReplicaTensor
/-!
# One finite sum controls every translated polynomial reading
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

def amplitude (I : Laws M) (t : Label M N) :=
  ∫ V, (tag t V:ℂ)*I.a V ∂prior M

def energy (N : ℕ) (I : Laws M) := ∑ t : Label M N, ‖amplitude I t‖^2

def centred (N : ℕ) (I : Laws M) (W : Field M) :=
  ∫ V, (overlap N (V*W⁻¹):ℂ)*I.a V ∂prior M

lemma tag_int (I : Laws M) (t : Label M N) :
    Integrable (fun V => (tag t V:ℂ)*I.a V) (prior M) := by
  apply I.ia.bdd_mul (c:=1)
    (Complex.continuous_ofReal.comp (tag_cont _)).aestronglyMeasurable
  refine Eventually.of_forall fun V => ?_
  rw [Function.comp_apply,Complex.norm_real,Real.norm_eq_abs]
  have z : tag t V ^ 2 ≤ 1 := (single_le_sum (f:=fun s => tag s V ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ t)).trans_eq (norm_tag N V)
  exact abs_le.mpr ⟨by nlinarith only [z],by nlinarith only [z]⟩

theorem centred_eq (N : ℕ) (I : Laws M) (W : Field M) :
    centred N I W = ∑ t : Label M N, amplitude I t * (tag t W:ℂ) := by
  have r (V : Field M) : (overlap N (V*W⁻¹):ℂ)*I.a V =
      ∑ t : Label M N, ((tag t V:ℂ)*I.a V)*(tag t W:ℂ) := by
    rw [resolution, Complex.ofReal_sum, Finset.sum_mul]
    exact sum_congr rfl fun _ _ => by rw [Complex.ofReal_mul,mul_right_comm]
  simp only [centred,r]
  rw [integral_finsetSum _ (fun t _ => (tag_int I t).mul_const _)]
  simp only [integral_mul_const,amplitude]

theorem centre_bound (N : ℕ) (I : Laws M) (W : Field M) :
    ‖centred N I W‖^2 ≤ energy N I := by
  rw [centred_eq]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have y := Finset.sum_mul_sq_le_sq_mul_sq univ
    (fun t : Label M N => ‖amplitude I t‖) (fun t => |tag t W|)
  simpa only [sq_abs,norm_tag,mul_one,energy] using y

#print axioms centre_bound

end Replica

end Probe
end YMCS.Level.PureGuard

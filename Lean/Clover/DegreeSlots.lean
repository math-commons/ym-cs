import TwinCriterion
/-!
# Test the same signed coefficient vector at different link copies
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

abbrev Targets (M : Shape) (N : ℕ) := Links M → Fin N → SU

def read (b : Label M N) (Y : Targets M N) :=
  ∏ e, ∏ i, axis (Y e i) (b e i)

def lens (Y : Targets M N) (U : Field M) :=
  ∏ e, ∏ i, soft (U e * (Y e i)⁻¹)

lemma reproduce (Y H : Targets M N) :
    (∏ e, ∏ i, soft (H e i*(Y e i)⁻¹)) =
      ∑ b : Label M N, read b H * read b Y := by
  simp only [expand]
  simp_rw [Fintype.prod_sum (κ:=fun _ : Fin N => Fin 5)]
  rw [Fintype.prod_sum (κ:=fun _ : Links M => Fin N → Fin 5)]
  simp only [prod_mul_distrib,read]

lemma unit_read (Y : Targets M N) : ∑ b : Label M N, (read b Y)^2 = 1 := by
  simpa [sq,q_one] using (reproduce Y Y).symm

theorem lens_bound (e : TestAt N S I) (Y : Targets M N) :
    ‖∫ V, (lens Y V:ℂ)*I.a V ∂prior M‖ ≤ exp (S/8)*‖I.trace‖ := by
  have r (V : Field M) : (lens Y V:ℂ)*I.a V =
      ∑ b : Label M N, ((tag b V:ℂ)*I.a V)*(read b Y:ℂ) := by
    have c : lens Y V = ∑ b : Label M N, tag b V * read b Y :=
      reproduce Y (fun e _ => V e)
    rw [c, Complex.ofReal_sum, Finset.sum_mul]
    exact sum_congr rfl fun _ _ => by rw [Complex.ofReal_mul,mul_right_comm]
  simp only [r]
  rw [integral_finsetSum _ (fun b _ => (tag_int I b).mul_const _)]
  simp only [integral_mul_const]
  rw [TestAt,pairing_eq,Complex.ofReal_re] at e
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,← Real.exp_nat_mul,show ((2:ℕ):ℝ)*(S/8) = S/4 by push_cast; ring]
  refine le_trans ?_ e
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have y := Finset.sum_mul_sq_le_sq_mul_sq univ
    (fun t : Label M N => ‖amplitude I t‖) (fun t => |read t Y|)
  simpa only [sq_abs,unit_read,mul_one,energy,amplitude] using y

#print axioms lens_bound

end LinearDegree

end Replica

end Probe
end YMCS.Level.PureGuard


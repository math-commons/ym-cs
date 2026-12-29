import CellPolynomial
set_option autoImplicit false
open MeasureTheory Filter Finset Matrix Real
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Forest.Coupling
noncomputable section
variable {M N D H : Shape} {B : ℝ} {k : ℤ} {m n : ℕ}

def polynomial (B : ℝ) (n : ℕ) (U : Field M) :=
  ∏ x : Site M, ∏ i : Axis, plaquette B n (face U x (i+1) (i+2))

def regulated (B : ℝ) (n : ℕ) (k : ℤ) (U : Field M) :=
  polynomial B n U * ‖determinant k U‖^2

lemma polynomial_pos (p : 0 ≤ B) (n : ℕ) (U : Field M) : 0 < polynomial B n U :=
  prod_pos (fun _ _ => prod_pos (fun _ _ => plaquette_pos p _ _))

lemma polynomial_bound (p : 0 ≤ B) (n : ℕ) (U : Field M) :
    polynomial B n U ≤ 1 :=
  prod_le_one (fun _ _ => (prod_pos fun _ _ => plaquette_pos p _ _).le)
    (fun _ _ => prod_le_one (fun _ _ => (plaquette_pos p _ _).le)
      (fun _ _ => plaquette_bound p _ _))

lemma polynomial_limit (B : ℝ) (U : Field M) :
    Tendsto (fun n => polynomial B n U) atTop (𝓝 (gauge B U)) := by
  simp only [gauge,energy,mul_sum,← sum_neg_distrib,Real.exp_sum]
  exact tendsto_finsetProd _ fun x _ => tendsto_finsetProd _ fun i _ =>
    plaquette_limit _ _

lemma polynomial_cont (B : ℝ) (n : ℕ) :
    Continuous (polynomial (M := M) B n) := by
  unfold polynomial
  apply continuous_finsetProd
  intro x _
  apply continuous_finsetProd
  intro i _
  have g := Complex.continuous_re.comp
    ((continuous_subtype_val.comp (face_continuous (N := M) x (i+1) (i+2))).matrix_trace)
  unfold plaquette shiftCost
  fun_prop

lemma regulated_cont (B : ℝ) (n : ℕ) (k : ℤ) :
    Continuous (regulated (M := M) B n k) :=
  (polynomial_cont _ _).mul ((determinant_continuous k).norm.pow _)

lemma regulated_nonneg (p : 0 ≤ B) (n : ℕ) (k : ℤ) (U : Field M) :
    0 ≤ regulated B n k U :=
  mul_nonneg (polynomial_pos p _ _).le (sq_nonneg _)

end
end YMCS.Torus.Vacuum.Forest.Coupling

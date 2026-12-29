import BareDet
import PowerLog
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
open Colour Real Comparison
variable {M N : Shape} {F : Field M → ℝ} {B r C c d u D t : ℝ}
variable {W : Laws N} {X Y : Laws M}
variable {f : Test M} {S T A z R : ℝ}
open Prediction Cells Schur.Estimate LatticePaths
variable {l : ℕ+} {s ρ τ : ℝ} {k : ℤ} {n : ℕ}
variable {I J : Laws (fine l M)}
variable {H K γ : ℝ} {M' N' : Shape} {W' : Laws N'} {X' Y' : Laws M'}

open scoped Matrix.Norms.L2Operator
open WilsonFree
namespace Repeated
variable {ε : ℝ} {U : Field M} {V : Field N} {x : Site M} {y : Site N} {m : ℕ}

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable [Nonempty ι]

lemma decay {A : Matrix ι ι ℂ} (p : ‖A‖ ≤ t) (j : ι) (i : ι) (n : ℕ) :
    ‖(A^n) j i‖ ≤ t^n :=
  (SpectralRows.entryBound _ _ _).trans ((norm_pow_le A n).trans
    (pow_le_pow_left₀ (norm_nonneg _) p n))

omit [Nonempty ι] in
open scoped Matrix.Norms.Operator NNReal in
lemma log_rows (A : Matrix ι ι ℂ) (p : 0 ≤ t) (h : t < 1)
    (a : ∀ i j (n : ℕ), ‖(A^n) i j‖ ≤ t^n) :
    Complex.exp (-∑' n : ℕ, TraceSeries.coeff n • (A^(n+1)).trace) = (1-A).det := by
  refine TraceSeries.log_of_powers (C := Fintype.card ι) A p (fun n => ?_) h
  let u : ℝ≥0 := ⟨(Fintype.card ι:ℝ)*t^n,by positivity⟩
  change (↑‖A^n‖₊ : ℝ) ≤ ↑u
  rw [Matrix.linfty_opNNNorm_def,NNReal.coe_le_coe]
  refine Finset.sup_le fun i _ => ?_
  rw [← NNReal.coe_le_coe,NNReal.coe_sum]
  exact (sum_le_sum fun j _ => a i j n).trans_eq (by simp; rfl)

def summand (A : Matrix ι ι ℂ) (n : ℕ) := TraceSeries.coeff n • (A^(n+1)).trace

lemma small_term {A : Matrix ι ι ℂ} (p : ‖A‖ ≤ t) (a : t < 1) (n : ℕ) :
    ‖summand A n‖ ≤ (Fintype.card ι:ℝ)*t^n := by
  have u := (norm_nonneg _).trans p
  rw [summand,norm_smul,Real.norm_eq_abs,abs_of_nonneg (TraceSeries.coeff_nonneg _)]
  refine (mul_le_of_le_one_left (norm_nonneg _) (TraceSeries.coeff_small n)).trans ?_
  rw [Matrix.trace]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ => decay p i i (n+1)).trans ?_)
  simp only [sum_const,card_univ,nsmul_eq_mul,pow_succ]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) a.le) (by positivity)

theorem log_value {A : Matrix ι ι ℂ} (p : ‖A‖ ≤ t) (a : t < 1) :
    Real.log ‖(1-A).det‖ = -(∑' n, summand A n).re := by
  rw [← log_rows A ((norm_nonneg _).trans p) a (decay p),Complex.norm_exp,Real.log_exp,
    Complex.neg_re]
  rfl

end Repeated

end
end YMCS.Torus.Vacuum.Forest

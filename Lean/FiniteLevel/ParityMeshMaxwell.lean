import ParityMeshComparison
/-!
# Uniform bound for the other line of the mixed Gaussian response

The two powers of the folded radius supplied by the curl row cancel
the two powers in the inverse Laplacian. Four periodic differences
then bound the unnormalized oscillating sum.
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Block.Wilson.Differences
open YMCS.Marked.FiniteLevel.MixedUV.Axial
open YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
open YMCS.Torus
open Bloch
variable {L : ℕ+}

def diagonalSymbol (k : Grid L) :=
  filterAt L k.2.1 * filterAt L k.2.2 *
    (omega L k.2.1 + omega L k.2.2) / stiffness k

theorem diagonal_control (d : ℕ) :
    Control Sample.span d (fun i n => diagonalSymbol (i.atZ n)) := by
  have h := ((Sample.window_match 1 d).value.mul (Sample.window_match 2 d).value).mul
    (((Sample.omega_control 1 d).add (Sample.omega_control 2 d)).mul (Sample.green d))
  have e (i : Sample) (n : ℕ) :
      (omega i.side (i.atZ n).2.1 / i.scale^2 + omega i.side (i.atZ n).2.2 / i.scale^2) *
          (Sample.laplace i n)⁻¹ =
        (omega i.side (i.atZ n).2.1 + omega i.side (i.atZ n).2.2) /
          stiffness (i.atZ n) := by
    rw [← add_div,Sample.laplace,inv_div,← mul_div_assoc,div_mul_cancel₀ _ (pow_ne_zero _ i.scale_pos.ne')]
  change Control Sample.span d (fun i n => filterAt i.side (i.atZ n).2.1 *
    filterAt i.side (i.atZ n).2.2 * ((omega i.side (i.atZ n).2.1 / i.scale^2 +
      omega i.side (i.atZ n).2.2 / i.scale^2) * (Sample.laplace i n)⁻¹)) at h
  simp only [e,← mul_div_assoc] at h
  exact h

lemma diagonal_fourth :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℕ+) (k : Grid L),
      |fourth (fun n => diagonalSymbol (translate n k))| ≤ C * decay k := by
  obtain ⟨C,h,e⟩ := (diagonal_control 4).fourth_bound
  refine ⟨C,h,fun L k => ?_⟩
  have a := e ⟨L,k,k⟩
  rw [abs_mul,abs_of_pos (pow_pos (Sample.span_pos _) 4),mul_comm] at a
  rw [decay,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  exact a

lemma diagonal_read (L : ℕ+) (n : ℕ) :
    cov rowX rowX L n = read (L:=L) diagonalSymbol n / (L:ℂ)^3 := by
  rw [cov,transform3,← sum_grid,read]
  simp only [Fintype.sum_prod_type,Fourier.symbol,gram_xx,diagonalSymbol,stiffness,
    Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_mul]

theorem uniform_diagonal (m : ℕ+) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℕ+) (n : ℕ), L.val = 8*m.val*n →
      |(n:ℝ)^3 * (cov rowX rowX L n).re| ≤ C := by
  obtain ⟨A,a,h⟩ := diagonal_fourth
  let C := A * (2 * series)^3 / ‖turn m - 1‖^4
  refine ⟨C,by have := series_nn; unfold C; positivity,fun L n e => ?_⟩
  have u : ‖read (L:=L) diagonalSymbol n‖ ≤ C := fixed_read m e a (h L)
  have t : (n:ℝ) ≤ L := by
    exact_mod_cast (show n ≤ L.val from e.symm ▸ Nat.le_mul_of_pos_left n (by positivity))
  have p : (0:ℝ) < L := by positivity
  rw [diagonal_read L,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)^3)]
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) t 3)
    (Complex.abs_re_le_norm _) (abs_nonneg _) (by positivity)).trans ?_
  rw [norm_div,norm_pow,Complex.norm_natCast,mul_div_cancel₀ _ (pow_ne_zero _ p.ne')]
  exact u

#print axioms diagonal_control
#print axioms diagonal_read
#print axioms uniform_diagonal
end YMCS.Curvature.Block.Wilson.Differences
end

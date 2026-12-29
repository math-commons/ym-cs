import GramCovariant
/-!
# The real site sum is the Wilson determinant modulus at integer level
-/
set_option autoImplicit false
open Matrix Filter Finset
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator Classical
namespace YMCS.Torus.WilsonFree.Gram
noncomputable section
variable {N : Shape}
open YMCS.Ward.Path YMCS.RootCount YMCS.AbsoluteSeries YMCS.KernelRows
open YMCS.SpectralRows YMCS.SpatialCost Real
open YMCS.RowSubstitution YMCS.Evaluation YMCS.AbsoluteComposition
open YMCS.MeanSeries
variable {J : Type} {r ρ : ℝ} {p : J → Point N 1} {hr : 0 ≤ r}


variable {C q : ℝ} (d : Allowed r ρ C q) {T : Input N J}
    (h : Fits p d.pos.le T 1)

def scalar (N : Shape) (k : ℕ) := ((1/5:ℝ) ^ Fintype.card (State N))⁻¹ ^ k
lemma scalar_pos (N : Shape) (k : ℕ) : 0 < scalar N k := by unfold scalar; positivity

def localPart (k : ℕ) (ρ : ℝ) (T : Input N J) (x : Site N) :=
  ((k:ℝ)/2) • root (residual ρ T) x

include h
theorem local_price (k : ℕ) (x : Site N) :
    cost (w p d.pos.le {locate x}) (localPart k ρ T x) ≤ (2*rateCost C q)*k := by
  rw [localPart,scaleCost,abs_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left (per_site (sum_log d h).2 x)
    (by positivity : 0 ≤ (k:ℝ)/2)).trans_eq (by ring)

theorem half_sum {v : Value (J →₀ ℕ)} {u : Vacuum.Space N}
    (hv : RealPoint v) (hu : Reads T v u) :
    ‖(dirac (chart ρ u)).det‖ =
      ((1/5:ℝ) ^ Fintype.card (State N))⁻¹ *
        exp ((∑ x, evaluate v (root (residual ρ T) x)).re / 2) := by
  have a := congrArg norm (exp_total d h v)
  rw [Complex.norm_exp,read_change d.rad.le d.cap h hv hu,defect,sub_sub_cancel,
    det_mul,det_conjTranspose,norm_mul] at a
  change _ = ‖star (scaled (chart ρ u)).det‖ * ‖(scaled (chart ρ u)).det‖ at a
  rw [norm_star,← sq] at a
  have e : exp ((∑ x, evaluate v (root (residual ρ T) x)).re / 2) =
      ‖(scaled (chart ρ u)).det‖ := by
    rw [← Real.sqrt_sq (norm_nonneg _),← a,Real.exp_half]
  rw [e,scaled,← Complex.coe_smul,det_smul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/5),inv_mul_cancel_left₀ (by positivity)]

theorem modulus (k : ℕ) {v : Value (J →₀ ℕ)} {u : Vacuum.Space N}
    (hv : RealPoint v) (hu : Reads T v u) :
    ‖determinant k (chart ρ u)‖ =
      scalar N k * exp (∑ x, evaluate v (localPart k ρ T x)).re := by
  rw [determinant,if_neg (not_lt.mpr (Int.natCast_nonneg k)),Int.natAbs_natCast,
    norm_pow,half_sum d h hv hu,mul_pow,scalar,← Real.exp_nat_mul]
  simp only [localPart,map_smul,Complex.real_smul,← Finset.mul_sum,Complex.re_ofReal_mul]
  congr 2
  ring

#print axioms local_price
#print axioms modulus

end
end YMCS.Torus.WilsonFree.Gram

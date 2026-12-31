import ParityGaussianStein
import Mathlib.Analysis.InnerProductSpace.Trace
/-!
# Quadratic Gaussian integration by parts

Write Q(A,z) = ⟪z, A z⟫, with no factor one half. Summing Stein's
identity over an orthonormal basis produces one trace and one
contraction with the derivative of the other observable.
-/
set_option autoImplicit false
noncomputable section
open Filter Topology MeasureTheory ProbabilityTheory Finset
open scoped Classical RealInnerProductSpace
namespace YMCS.Curvature.Block.Matching.Wick
variable {E : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable (A : E →L[ℝ] E)

def Q (z : E) := ⟪z,A z⟫
def tr := LinearMap.trace ℝ E A.toLinearMap
def shift (f : E → ℝ) (z : E) := fderiv ℝ f z (A z)
def mode (u : E) := (innerSL ℝ u).comp A

section
omit [MeasurableSpace E] [BorelSpace E]
variable {ι : Type} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
include b

omit [FiniteDimensional ℝ E] in
lemma Q_sum (z : E) : Q A z = ∑ i, mode A (b i) z * ⟪b i,z⟫ := by
  rw [Q,real_inner_comm,← b.sum_inner_mul_inner (A z) z]
  exact sum_congr rfl fun i _ => congrArg (· * ⟪b i,z⟫) (real_inner_comm _ _)

omit [FiniteDimensional ℝ E] in
lemma shift_sum (f : E → ℝ) (z : E) :
    shift A f z = ∑ i, mode A (b i) z * fderiv ℝ f z (b i) := by
  have h := congrArg (fderiv ℝ f z) (b.sum_repr' (A z))
  simp only [map_sum,map_smul,smul_eq_mul] at h
  exact h.symm

omit [FiniteDimensional ℝ E] in
lemma tr_sum : tr A = ∑ i, mode A (b i) (b i) :=
  LinearMap.trace_eq_sum_inner A.toLinearMap b

omit b in
lemma Q_poly : Poly (Q A) := by
  let u := stdOrthonormalBasis ℝ E
  rw [show Q A = _ from funext (Q_sum A u)]
  exact Poly.sum univ _ fun i _ => (Poly.lin _).mul (Poly.lin (innerSL ℝ (u i)))

omit b in
lemma shift_poly {f : E → ℝ} (h : Poly f) : Poly (shift A f) := by
  let u := stdOrthonormalBasis ℝ E
  rw [show shift A f = _ from funext (shift_sum A u f)]
  exact Poly.sum univ _ fun i _ => (Poly.lin _).mul (h.direction _)

end

theorem quadratic_stein {f : E → ℝ} (h : Poly f) :
    (∫ z, Q A z * f z ∂stdGaussian E) =
      tr A * (∫ z, f z ∂stdGaussian E) + ∫ z, shift A f z ∂stdGaussian E := by
  let b := stdOrthonormalBasis ℝ E
  let P := fun i => mode A (b i)
  let g := fun i => fun z => P i z * f z
  have e (i) : Poly (g i) := (Poly.lin _).mul h
  have d (i) (z) : fderiv ℝ (g i) z (b i) =
      P i z * fderiv ℝ f z (b i) + P i (b i) * f z := by
    unfold g
    rw [fderiv_fun_mul (P i).differentiableAt (h.diff _),(P i).hasFDerivAt.fderiv,
      _root_.add_apply,_root_.smul_apply,_root_.smul_apply,smul_eq_mul,smul_eq_mul,mul_comm (f z)]
  have k := sum_congr (s₁:=univ) rfl (fun i _ => stein (e i) (b i))
  have m (i) : Integrable (fun z => g i z * ⟪b i,z⟫) (stdGaussian E) :=
    ((e i).mul (Poly.lin (innerSL ℝ (b i)))).integrable _
  rw [← integral_finsetSum _ (fun i _ => m i),
    ← integral_finsetSum _ (fun i _ => ((e i).direction (b i)).integrable _)] at k
  rw [add_comm,← integral_const_mul,← integral_add ((shift_poly A h).integrable _)
    ((h.integrable _).const_mul _)]
  refine Eq.trans (integral_congr_ae ?_) (k.trans (integral_congr_ae ?_))
  · filter_upwards with z
    rw [Q_sum A b,sum_mul]
    exact sum_congr rfl fun i _ => mul_right_comm _ _ _
  filter_upwards with z
  simp only [d,sum_add_distrib,shift_sum A b,tr_sum A b,sum_mul]
  rfl

theorem mean : (∫ z, Q A z ∂stdGaussian E) = tr A := by
  simpa [shift] using quadratic_stein A (Poly.const 1)

#print axioms Q_poly
#print axioms shift_poly
#print axioms quadratic_stein
#print axioms mean
end YMCS.Curvature.Block.Matching.Wick
end

import WilsonMomentFold
/-!
# Finite tilted measures with exact two-sided moment values
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

variable {n : ℕ} {F : ℕ → ℝ}
open Time.Beam
open scoped ENNReal NNReal
variable {G : ℝ → ℝ} {θ s t δ x : ℝ} {m : ℕ}


namespace Atoms
variable (D : Atoms n)
def massAt (s : ℝ) (i : Fin (n+2)) :=
  D.mass i * D.base i ^ n * (bead n (D.live i)).val ^ (-s)

lemma massAt_nonneg (s : ℝ) (i : Fin (n+2)) : 0 ≤ D.massAt s i :=
  mul_nonneg (mul_nonneg (D.pos i) (pow_nonneg (D.live i) _))
    (Real.rpow_nonneg (bead_pos _ _).le _)

def law (s : ℝ) : FiniteMeasure Band :=
  ⟨∑ i : Fin (n+2), ENNReal.ofReal (D.massAt s i) •
      Measure.dirac (bead n (D.live i)),by
      constructor
      rw [Measure.finsetSum_apply]
      exact ENNReal.sum_lt_top.mpr (fun i _ => by simp)⟩

theorem read_law (s t : ℝ) :
    heat (D.law s) (s+t) =
    ∑ i, D.mass i * D.base i ^ n * (bead n (D.live i)).val ^ t := by
  unfold heat law
  change (∫ x : Band, x.val ^ (s+t) ∂∑ i : Fin (n+2),
      ENNReal.ofReal (D.massAt s i) • Measure.dirac (bead n (D.live i))) = _
  rw [integral_finsetSum_measure]
  · refine sum_congr rfl (fun i _ => ?_)
    rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (D.massAt_nonneg _ _),
      smul_eq_mul,massAt,mul_assoc,← Real.rpow_add (bead_pos _ _),neg_add_cancel_left]
  intro i _
  exact (integrable_dirac (by simp)).smul_measure (by simp)

lemma shift_law (s t : ℝ) : heat (D.law s) (s+t) = heat (D.law 0) t := by
  rw [read_law]
  simpa only [zero_add] using (D.read_law 0 t).symm

lemma total : heat (D.law 0) 0 = D.value n := by
  simpa only [value,zero_add,Real.rpow_zero,mul_one] using D.read_law 0 0

lemma even_moments (s : ℝ) (u : m < n) :
    heat (D.law s) (s+delta n m) + heat (D.law s) (s+ -delta n m) =
      D.value (n+m) + D.value (n-m) := by
  rw [read_law,read_law,value,value,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl (fun i _ => ?_)
  rw [← mul_add,mul_assoc,bead_pair (D.live i) u,mul_add]

end Atoms

#print axioms Atoms.massAt_nonneg
#print axioms Atoms.law
#print axioms Atoms.read_law
#print axioms Atoms.shift_law
#print axioms Atoms.total
#print axioms Atoms.even_moments
end YMCS.Torus.WilsonLoop.Profile.Quadrature

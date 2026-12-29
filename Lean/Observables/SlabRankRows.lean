import InfiniteCloverGap

/-!
# Hilbert–Schmidt budget for a two-sided transfer
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.Padding
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart (dim height)
open LengthChange
variable {N : Shape} {a b j r s l n m t : ℕ} {β : ℝ} {k : ℤ}
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}

open scoped Matrix.Norms.Frobenius InnerProductSpace

def flat (A : Mat I) : EuclideanSpace ℂ (I × I) :=
  WithLp.toLp 2 fun z => A z.1 z.2

def dualRow (U : Mat I) (p : I × I) : EuclideanSpace ℂ (I × I) :=
  WithLp.toLp 2 fun z => conj (U p.1 z.1 * U z.2 p.2)

lemma flat_norm (A : Mat I) : ‖flat A‖^2 = ‖A‖^2 := by
  rw [EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type,
    Matrix.frobenius_norm_def,← Real.sqrt_eq_rpow,Real.sq_sqrt (by positivity)]
  simp only [Real.rpow_two];rfl

lemma flat_entry (U A : Mat I) (p : I × I) :
    ⟪dualRow U p,flat A⟫_ℂ = (U*A*U) p.1 p.2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fintype.sum_prod_type]
  simp only [dualRow,flat,WithLp.ofLp_toLp,Pi.star_apply,Complex.star_def,starRingEnd_self_apply,
    Matrix.mul_apply,Finset.sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma row_budget (U : Mat I) :
    ∑ p, ‖dualRow U p‖^2 = (‖U‖^2)^2 := by
  rw [← flat_norm,EuclideanSpace.norm_sq_eq,sq (∑ _ : I × I, _)]
  simp only [EuclideanSpace.norm_sq_eq,dualRow,flat,WithLp.ofLp_toLp,Complex.norm_conj,
    norm_mul,mul_pow,Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]

lemma double_bessel (U : Mat I) (A : Fin m → Mat I)
    (o : Orthonormal ℂ (fun i => flat (A i))) :
    ∑ i, ‖U*A i*U‖^2 ≤ (‖U‖^2)^2 := by
  have e (i) : ‖U*A i*U‖^2 = ∑ p, ‖⟪flat (A i),dualRow U p⟫_ℂ‖^2 := by
    rw [← flat_norm,EuclideanSpace.norm_sq_eq]
    refine sum_congr rfl fun p _ => ?_
    rw [norm_inner_symm,flat_entry]
    rfl
  simp_rw [e]
  rw [sum_comm,← row_budget]
  exact sum_le_sum fun _ _ => Orthonormal.sum_inner_products_le _ o

#print axioms flat_norm
#print axioms flat_entry
#print axioms row_budget
#print axioms double_bessel

end YMCS.Marked.Padding

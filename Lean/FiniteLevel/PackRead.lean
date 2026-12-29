import PackEstimate
/-!
# Off-diagonal probe integrals, retaining the complex phase of every entry
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.FiniteLevel.Packing
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart (dim height)
open LengthChange Padding
open scoped Matrix.Norms.Frobenius
variable {N : Shape} {a b j r s l n m t u v : ℕ} {β : ℝ}
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}


lemma expanded {D A : Type} [MeasurableSpace D] [MeasurableSpace A]
    {μ : Measure D} {H : D → ℂ} {u v : D → A}
    (h : Integrable H μ) (a : Measurable u) (d : Measurable v)
    (f g : S → Mask A) (z w : S → ℂ) :
    ∫ x, H x * mixture f z (u x) * conj (mixture g w (v x)) ∂μ =
      ∑ i, ∑ j, z i * conj (w j) * ∫ x, H x * (f i).f (u x) * (g j).f (v x) ∂μ := by
  let L := fun i j x => z i * conj (w j) * (H x * (f i).f (u x) * (g j).f (v x))
  have t (i j : S) : Integrable (L i j) μ :=
    ((integrates (integrates h a (f i)) d (g j))).const_mul _
  have e (x) : H x * mixture f z (u x) * conj (mixture g w (v x)) =
      ∑ i, ∑ j, L i j x := by
    simp only [mixture,map_sum,map_mul,Complex.conj_ofReal,Finset.mul_sum,Finset.sum_mul,L]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    ring
  simp_rw [e]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => t i j)]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => t i j)]
  exact sum_congr rfl fun j _ => integral_const_mul _ _

def read (e : (N 2).val = r+1+r+1) (H : Torus.Field N → ℂ)
    (f g : Interior N r → ℂ) :=
  ∫ U, H U * f (early e U) * conj (g (late e U)) ∂prior N

lemma read_eq (e : (N 2).val = r+1+r+1) (T : Gate (model p j h) I)
    (f g : S → Mask (Interior N r)) (z w : S → ℂ) :
    LengthChange.gram (testMatrix T f z) (testMatrix T g w) =
      read e (charge β j l) (mixture f z) (mixture g w) := by
  unfold testMatrix read
  rw [gram_add,expanded (charge_int _ _ _ _) (early_meas e) (late_meas e)]
  simp only [LengthChange.gram,conjTranspose_sum,conjTranspose_smul,Complex.star_def,
    Matrix.sum_mul,trace_sum,smul_mul_assoc,trace_smul,smul_eq_mul,Finset.mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
  rw [mixed e T]
  ring

#print axioms expanded
#print axioms read_eq
end YMCS.Marked.FiniteLevel.Packing

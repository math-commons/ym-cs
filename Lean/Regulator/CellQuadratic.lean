import CellHalves
set_option autoImplicit false
open MeasureTheory Finset Matrix
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus
noncomputable section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {K L : X → X → ℂ}

namespace Bridge
open scoped ComplexOrder MatrixOrder
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]

open WilsonSlice TimeCycle
open scoped Kronecker

theorem gram_sum (A : S → Mat I) (z : S → ℂ) :
    0 ≤ ∑ i, ∑ j, z i * conj (z j) * trace ((A j)ᴴ * A i) := by
  let P := ∑ i, z i • A i
  have h := (posSemidef_conjTranspose_mul_self P).trace_nonneg
  convert h using 1
  simp only [P,conjTranspose_sum,conjTranspose_smul,Complex.star_def,Matrix.sum_mul,
    trace_sum,smul_mul_assoc,mul_smul_comm,trace_smul,smul_eq_mul,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

open Strip
variable {D A : Type} [MeasurableSpace D] [MeasurableSpace A]
    {μ : Measure D} {H : D → ℂ}

def mixture (f : S → Mask A) (z : S → ℂ) (x : A) :=
  ∑ i, z i * ↑((f i).f x)

lemma integrates (h : Integrable H μ) {u : D → A} (m : Measurable u)
    (f : Mask A) : Integrable (fun x => H x * (f.f (u x) : ℂ)) μ :=
  h.mul_bdd (Complex.measurable_ofReal.comp (f.meas.comp m)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => show ‖(f.f (u x) : ℂ)‖ ≤ 1 by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (f.pos _)]
      exact f.hi _)

end Bridge

end
end YMCS.Torus

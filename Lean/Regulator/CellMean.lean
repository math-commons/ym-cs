import CellPatchLaw
import Mathlib.Analysis.Convex.Integral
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

namespace Strip
open WilsonSlice TimeCycle
variable {X G : Type} [TopologicalSpace X] [TopologicalSpace G]
  [Group G] [MeasurableSpace G] {ν : Measure G} {m n : ℕ}
  (W : Open X G J ν)


open scoped Matrix.Norms.Operator
local instance mENorm : ContinuousENorm (Mat J) :=
  SeminormedAddGroup.toContinuousENorm

variable {H : Type} [MeasurableSpace H] {ξ : Measure H} {F : H → Mat J}

lemma mean_entry (h : Integrable F ξ) (i j : J) :
    (∫ a, F a ∂ξ) i j = ∫ a, F a i j ∂ξ :=
  ((entryLinearMap ℝ ℂ i j).toContinuousLinearMap.integral_comp_comm h).symm

lemma mean_trace (h : Integrable F ξ) :
    trace (∫ a, F a ∂ξ) = ∫ a, trace (F a) ∂ξ :=
  ((traceLinearMap J ℝ ℂ).toContinuousLinearMap.integral_comp_comm h).symm

lemma mean_sandwich (h : Integrable F ξ) (A : Matrix I J ℂ) (B : Matrix J I ℂ) :
    (∫ a, A * F a * B ∂ξ) = A * (∫ a, F a ∂ξ) * B := by
  let L : Mat J →ₗ[ℝ] Mat I :=
    { toFun := fun x => A * x * B
      map_add' := by intros; simp [Matrix.mul_add,Matrix.add_mul]
      map_smul' := by intros; simp }
  exact L.toContinuousLinearMap.integral_comp_comm h

lemma mean_adj (h : Integrable F ξ) (g : Integrable (fun a => (F a)ᴴ) ξ) :
    (∫ a, (F a)ᴴ ∂ξ) = (∫ a, F a ∂ξ)ᴴ := by
  ext i j
  rw [mean_entry g,conjTranspose_apply,mean_entry h]
  simp only [conjTranspose_apply,Complex.star_def,integral_conj]

lemma mean_pos [IsProbabilityMeasure ξ] (h : Integrable F ξ) (q : ∀ a, (F a).PosSemidef) :
    (∫ a, F a ∂ξ).PosSemidef := by
  have v : Convex ℝ {A : Mat J | A.PosSemidef} :=
    fun _ a _ b _ _ p r _ => (a.smul p).add (b.smul r)
  exact v.integral_mem SliceWeight.closed (Filter.Eventually.of_forall q) h

end Strip

end Bridge

end
end YMCS.Torus

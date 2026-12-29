import LoopTimeSlab
/-!
# Physical time smearing factors exactly through compression
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

open scoped NNReal InnerProductSpace
open Grid (Data)
open History
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : History → E}

namespace Transfer
variable (A : CommonTime.Flow E)

variable [CompleteSpace E] (B : E →L[ℂ] E) (d : ℝ≥0) {w : ℝ → ℂ}

lemma place_project (y : E) {t : ℝ} (p : t ∈ Set.Ioo 0 (d:ℝ)) :
    (place (reduced A) (compress A B) d t (project A y):E) = place A B d t y := by
  have q := Real.toNNReal_pos.mpr (sub_pos.mpr p.2)
  rw [place_apply,place_apply,reduced_apply,compress_apply,propagate_project A
    (Real.toNNReal_pos.mpr p.1),reduced_apply,propagate_project A q]

theorem slab_project (h : IntegrableOn w (Set.Ioo 0 (d:ℝ))) (y : E) :
    (slab (reduced A) (compress A B) d w (project A y):E) = slab A B d w y := by
  apply ext_inner_left ℂ
  intro x
  rw [← project_inner,slab_inner _ _ _ h,slab_inner _ _ _ h]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t p
  simp only [project_inner,place_project A B d y p]

theorem slab_compress (h : IntegrableOn w (Set.Ioo 0 (d:ℝ))) :
    compress A (slab A B d w) = slab (reduced A) (compress A B) d w := by
  apply ContinuousLinearMap.ext
  intro x
  rw [compress_apply,← slab_project A B d h,project_self,project_self]

theorem slab_mem (h : IntegrableOn w (Set.Ioo 0 (d:ℝ))) (y : E) : slab A B d w y ∈ support A := by
  rw [← slab_project A B d h]
  exact Subtype.property _

theorem slab_congr (D : E →L[ℂ] E) (h : IntegrableOn w (Set.Ioo 0 (d:ℝ)))
    (e : compress A B = compress A D) : slab A B d w = slab A D d w := by
  apply ContinuousLinearMap.ext
  intro x
  rw [← slab_project A B d h,← slab_project A D d h,e]

lemma slab_one : IntegrableOn (fun _ => (1:ℂ)) (Set.Ioo 0 (d:ℝ)) :=
  integrableOn_const (by simp)

def slabMean : E →L[ℂ] E := (d:ℝ)⁻¹ • slab A B d (fun _ => 1)

theorem slab_mean_vacuum {x : E} (p : CommonTime.invariant A x) :
    slabMean A B d x = (average A d (B x):E) := by
  rw [slabMean,_root_.smul_apply,slab_apply A B d (slab_one d),average,
    Submodule.coe_smul_of_tower,primitive]
  congr 1
  have i := (orbit_regularity A (B x)).intervalIntegrable 0 (d:ℝ) (μ:=volume)
  change _ = (support A).subtypeL (∫ t in (0:ℝ)..(d:ℝ), traceOrbit A (B x) t)
  rw [← ContinuousLinearMap.intervalIntegral_comp_comm _ i,
    intervalIntegral.integral_of_le (NNReal.coe_nonneg d),integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  simp only [one_smul,place_apply,p _,Submodule.subtypeL_apply,orbit_in_full A _ ht.1]

end Transfer

#print axioms Transfer.place_project
#print axioms Transfer.slab_project
#print axioms Transfer.slab_compress
#print axioms Transfer.slab_mem
#print axioms Transfer.slab_congr
#print axioms Transfer.slab_one
#print axioms Transfer.slabMean
#print axioms Transfer.slab_mean_vacuum

end YMCS.Torus.WilsonLoop.Time

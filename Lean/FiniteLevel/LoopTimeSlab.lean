import LoopTimeReadings
/-!
# Bochner integrals of bounded insertions in a physical time slab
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

variable (B : E →L[ℂ] E) (d : ℝ≥0) {w : ℝ → ℂ}

def place (t : ℝ) : E →L[ℂ] E :=
  A.T t.toNNReal * (B * A.T ((d:ℝ)-t).toNNReal)

lemma place_apply (t : ℝ) (y : E) :
    place A B d t y = A.T t.toNNReal (B (A.T ((d:ℝ)-t).toNNReal y)) := rfl

lemma place_norm (t : ℝ) : ‖place A B d t‖ ≤ ‖B‖ := by
  unfold place
  refine (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right (short A _) (norm_nonneg _)).trans ?_)
  rw [one_mul]
  exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left (short A _) (norm_nonneg _)).trans_eq
    (mul_one _))

variable [CompleteSpace E]

lemma place_cont : ContinuousOn (place A B d) (Set.Ioo 0 (d:ℝ)) := by
  intro t p
  have e := (norm_continuous A (Real.toNNReal_pos.mpr p.1)).comp
    (by fun_prop : ContinuousAt Real.toNNReal t)
  have k := (norm_continuous A (Real.toNNReal_pos.mpr (sub_pos.mpr p.2))).comp (f := fun s => ((d:ℝ)-s).toNNReal)
    (by fun_prop : ContinuousAt (fun s => ((d:ℝ)-s).toNNReal) t)
  exact (e.mul (continuousAt_const.mul k)).continuousWithinAt

lemma slab_integrable (h : IntegrableOn w (Set.Ioo 0 (d:ℝ))) :
    IntegrableOn (fun t => w t • place A B d t) (Set.Ioo 0 (d:ℝ)) :=
  Integrable.smul_bdd h ‖B‖ ((place_cont A B d).aestronglyMeasurable measurableSet_Ioo)
    (Eventually.of_forall (place_norm A B d))

def slab (w : ℝ → ℂ) : E →L[ℂ] E :=
  ∫ t in Set.Ioo 0 (d:ℝ), w t • place A B d t

lemma slab_norm (h : IntegrableOn w (Set.Ioo 0 (d:ℝ))) :
    ‖slab A B d w‖ ≤ (∫ t in Set.Ioo 0 (d:ℝ), ‖w t‖) * ‖B‖ := by
  rw [slab,← integral_mul_const]
  refine norm_integral_le_of_norm_le (Integrable.mul_const (Integrable.norm h) _) ?_
  exact Eventually.of_forall fun t => (norm_smul _ _).le.trans
    (mul_le_mul_of_nonneg_left (place_norm A B d t) (norm_nonneg _))

lemma slab_apply (h : IntegrableOn w (Set.Ioo 0 (d:ℝ))) (y : E) :
    slab A B d w y = ∫ t in Set.Ioo 0 (d:ℝ), w t • (place A B d t y) := by
  rw [slab,ContinuousLinearMap.integral_apply (slab_integrable A B d h)]
  rfl

lemma slab_inner (h : IntegrableOn w (Set.Ioo 0 (d:ℝ))) (x y : E) :
    ⟪x,slab A B d w y⟫_ℂ =
      ∫ t in Set.Ioo 0 (d:ℝ), w t * ⟪x,place A B d t y⟫_ℂ := by
  have i : IntegrableOn (fun t => w t • place A B d t y) (Set.Ioo 0 (d:ℝ)) :=
    (ContinuousLinearMap.apply ℂ E y).integrable_comp (slab_integrable A B d h)
  rw [slab_apply A B d h,← integral_inner i]
  simp only [inner_smul_right]

end Transfer

#print axioms Transfer.place_apply
#print axioms Transfer.place_norm
#print axioms Transfer.place_cont
#print axioms Transfer.slab_integrable
#print axioms Transfer.slab_norm
#print axioms Transfer.slab_apply
#print axioms Transfer.slab_inner

end YMCS.Torus.WilsonLoop.Time

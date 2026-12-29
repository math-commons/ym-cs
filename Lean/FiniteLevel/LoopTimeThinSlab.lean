import LoopTimeSlabSymmetry
/-!
# Shrinking a physical time slab recovers precisely the compressed insertion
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

variable [CompleteSpace E] (B : E →L[ℂ] E)

lemma slab_mean_estimate {d : ℝ≥0} (p : 0 < d) (x y : E) {c : ℝ}
    (h : ∀ t ∈ Set.Ioo 0 (d:ℝ), ‖place A B d t x - y‖ ≤ c) :
    ‖slabMean A B d x - y‖ ≤ c := by
  have i : IntegrableOn (fun t => (1:ℂ) • place A B d t x) (Set.Ioo 0 (d:ℝ)) :=
    (ContinuousLinearMap.apply ℂ E x).integrable_comp (slab_integrable A B d (slab_one d))
  simp only [one_smul] at i
  have j : IntegrableOn (fun _ => y) (Set.Ioo 0 (d:ℝ)) := integrableOn_const (by simp)
  have e : slabMean A B d x - y =
      (d:ℝ)⁻¹ • ∫ t in Set.Ioo 0 (d:ℝ), place A B d t x - y := by
    rw [slabMean,_root_.smul_apply,slab_apply A B d (slab_one d),integral_sub i j,smul_sub,
      integral_const,measureReal_restrict_apply_univ,Real.volume_real_Ioo,sub_zero,
      max_eq_left (NNReal.coe_nonneg d),inv_smul_smul₀ (NNReal.coe_pos.mpr p).ne']
    simp only [one_smul]
  rw [e,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (NNReal.coe_pos.mpr p)),
    inv_mul_le_iff₀ (NNReal.coe_pos.mpr p),mul_comm]
  have b := norm_setIntegral_le_of_norm_le_const (μ:=volume) (f:=fun t => place A B d t x - y)
    (by simp : volume (Set.Ioo 0 (d:ℝ)) < ⊤) h
  rwa [Real.volume_real_Ioo,sub_zero,max_eq_left (NNReal.coe_nonneg d)] at b

lemma positive_orbit_limit (x : E) :
    Tendsto (fun t : ℝ => A.T t.toNNReal x) (𝓝[>] 0) (𝓝 (project A x:E)) := by
  apply (right_limit A x).comp (f:=Real.toNNReal)
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have h := (show Continuous Real.toNNReal by fun_prop).tendsto 0
    rw [Real.toNNReal_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  exact Eventually.mono self_mem_nhdsWithin fun _ h => Real.toNNReal_pos.mpr h

theorem slab_mean_limit (x : E) :
    Tendsto (fun d => slabMean A B d x) (𝓝[>] 0) (𝓝 (project A (B (project A x:E)):E)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε p
  have r := (B.continuous.tendsto _).comp (positive_orbit_limit A x)
  have s := positive_orbit_limit A (B (project A x:E))
  obtain ⟨δ,a,u⟩ := Metric.tendsto_nhdsWithin_nhds.mp r (ε/3) (by positivity)
  obtain ⟨η,b,v⟩ := Metric.tendsto_nhdsWithin_nhds.mp s (ε/3) (by positivity)
  refine ⟨min δ η,lt_min a b,?_⟩
  intro d hd h
  rw [NNReal.dist_eq,NNReal.coe_zero,sub_zero,abs_of_nonneg (NNReal.coe_nonneg d),lt_min_iff] at h
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (slab_mean_estimate A B hd x _ (c:=ε/3+ε/3) ?_) (by linarith)
  intro t ht
  have m := u (show (d:ℝ)-t ∈ Set.Ioi 0 from sub_pos.mpr ht.2) (by
    rw [Real.dist_eq,sub_zero,abs_of_pos (sub_pos.mpr ht.2)]
    exact (sub_lt_self _ ht.1).trans h.1)
  have n := v (show t ∈ Set.Ioi 0 from ht.1) (by
    rw [Real.dist_eq,sub_zero,abs_of_pos ht.1]
    exact ht.2.trans h.2)
  rw [dist_eq_norm] at m n
  rw [place_apply]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (A.T t.toNNReal (B (project A x:E))) _).trans ?_
  rw [← map_sub]
  exact add_le_add (((A.contract _ _).trans_lt m).le) n.le

theorem slab_mean_recovery (D : E →L[ℂ] E) :
    (∀ d : ℝ≥0, 0 < d → slabMean A B d = slabMean A D d) ↔ compress A B = compress A D := by
  constructor
  · intro h
    apply ContinuousLinearMap.ext
    intro x
    have e := tendsto_nhds_unique_of_eventuallyEq (slab_mean_limit A B x)
      (slab_mean_limit A D x) (Eventually.mono self_mem_nhdsWithin fun d p =>
        congrArg (fun K : E →L[ℂ] E => K (x:E)) (h d p))
    rw [project_self] at e
    exact Subtype.ext e
  intro h d _
  rw [slabMean,slabMean,slab_congr _ _ _ D (slab_one d) h]

end Transfer

#print axioms Transfer.slab_mean_estimate
#print axioms Transfer.positive_orbit_limit
#print axioms Transfer.slab_mean_limit
#print axioms Transfer.slab_mean_recovery

end YMCS.Torus.WilsonLoop.Time

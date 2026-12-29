import LoopTimeLateEnergy
/-!
# A fixed positive averaging width retains a total family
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

open CommonTime
variable [CompleteSpace E]

omit [CompleteSpace E] in
lemma diff_one (x : E) : diff A 1 x = delta A x := by
  rw [diff_apply,delta,NNReal.coe_one,inv_one,one_smul]

lemma fixed_mean (x : support A) (h : invariant (reduced A) x) {r : ℝ≥0} (q : 0 < r) :
    average A r (x:E) = x := by
  have e : traceOrbit A (x:E) = fun _ => x := by
    ext t
    rw [traceOrbit,project_self,h]
  rw [average,primitive,e,intervalIntegral.integral_const,sub_zero,inv_smul_smul₀
    (NNReal.coe_pos.mpr q).ne']

lemma mean_kernel {r : ℝ≥0} (q : 0 < r) (x : support A) (h : average A r (x:E) = 0) :
    x = 0 := by
  have k := mean_graph A (x:E) r
  rw [project_self,h] at k
  have n : diff (reduced A) r x = 0 :=
    LinearPMap.mem_graph_snd_inj _ k ((hamiltonian (reduced A)).graph.zero_mem) rfl
  rw [diff_apply,smul_eq_zero] at n
  have m : (reduced A).T r x = x :=
    (sub_eq_zero.mp (n.resolve_left (inv_ne_zero (NNReal.coe_pos.mpr q).ne'))).symm
  have v (s : ℝ≥0) (p : s ≤ r) : (reduced A).T s x = x := by
    have b (u : ℝ≥0) (a : u ≤ r) : ‖(reduced A).T u x‖ = ‖x‖ := by
      have z := decreasing (reduced A) a x
      rw [m] at z
      exact le_antisymm ((reduced A).contract u x) z
    have j : ‖x - (reduced A).T s x‖^2 = 0 := by
      have l : ⟪x,(reduced A).T s x⟫_ℂ = ⟪(reduced A).T (s/2) x,(reduced A).T (s/2) x⟫_ℂ := by
        rw [(reduced A).symm,← (reduced A).law,add_halves]
      rw [norm_sub_sq (𝕜 := ℂ),b s p,l,inner_self_eq_norm_sq,b (s/2) ((half_le_self bot_le).trans p)]
      ring
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp j))).symm
  have e : primitive A (x:E) r = (r:ℝ) • x := by
    have g : Set.EqOn (traceOrbit A (x:E)) (fun _ => x) (Set.uIcc 0 (r:ℝ)) := by
      rw [Set.uIcc_of_le (NNReal.coe_nonneg r)]
      intro t ht
      rw [traceOrbit,project_self,v t.toNNReal (Real.toNNReal_le_iff_le_coe.mpr ht.2)]
    rw [primitive,intervalIntegral.integral_congr g,intervalIntegral.integral_const,sub_zero]
  rwa [average,e,inv_smul_smul₀ (NNReal.coe_pos.mpr q).ne'] at h

theorem mean_total {I : Type} {u : I → E} {r : ℝ≥0} (q : 0 < r)
    (d : Dense (Submodule.span ℂ (Set.range u) : Set E)) :
    Dense (Submodule.span ℂ (Set.range (fun i => average A r (u i))) : Set (support A)) := by
  let C := Submodule.span ℂ (Set.range (fun i => average A r (u i)))
  let L := meanMap A r
  have m : Submodule.span ℂ (Set.range u) ≤ C.comap L.toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    exact Submodule.subset_span (s := Set.range (fun i => average A r (u i)))
      (show L (u i) ∈ _ from ⟨i,rfl⟩)
  have e : Set.MapsTo L (Submodule.span ℂ (Set.range u)) C := fun _ p => m p
  rw [Submodule.dense_iff_topologicalClosure_eq_top]
  let D := C.topologicalClosure
  change D = ⊤
  rw [← Submodule.orthogonal_eq_bot_iff]
  apply eq_bot_iff.mpr
  intro x h
  change x = 0
  apply mean_kernel A q x
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  have k := (D.mem_orthogonal' x).mp h _ (e.closure L.continuous (d (average A r (x:E))))
  rw [show L = meanMap A r from rfl,meanMap_apply,mean_duality,project_self] at k
  exact k

end Transfer

#print axioms Transfer.diff_one
#print axioms Transfer.fixed_mean
#print axioms Transfer.mean_kernel
#print axioms Transfer.mean_total

end YMCS.Torus.WilsonLoop.Time

import LoopTimeContactSpace
/-!
# The zero-time strong limit is the projection onto the propagating subspace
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

variable [CompleteSpace E]

abbrev project : E →L[ℂ] support A := (support A).orthogonalProjectionOnto

lemma inner_project (x : support A) (y : E) :
    ⟪x,project A y⟫_ℂ = ⟪(x:E),y⟫_ℂ :=
  Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left _ _

lemma project_inner (x : E) (y : support A) :
    ⟪project A x,y⟫_ℂ = ⟪x,(y:E)⟫_ℂ := by
  rw [← inner_conj_symm,inner_project,inner_conj_symm]

lemma project_self (x : support A) : project A (x:E) = x :=
  Submodule.orthogonalProjectionOnto_mem_subspace_eq_self x

lemma project_mem {x : E} (h : x ∈ support A) : (project A x:E) = x :=
  Submodule.starProjection_eq_self_iff.mpr h

lemma project_short (x : E) : ‖project A x‖ ≤ ‖x‖ :=
  ((project A).le_of_opNorm_le (Submodule.orthogonalProjectionOnto_norm_le (support A)) x).trans_eq (one_mul _)

lemma propagate_project {t : ℝ≥0} (p : 0 < t) (x : E) :
    A.T t (project A x:E) = A.T t x := by
  apply ext_inner_right ℂ
  intro y
  rw [A.symm,A.symm]
  exact project_inner A x ⟨_,in_support A p y⟩

theorem continuous_on_support {x : E} (h : x ∈ support A) :
    Continuous (fun t => A.T t x) := by
  have k : x ∈ closure ((A.T 1).range : Set E) := by
    rw [← Submodule.topologicalClosure_coe,closed_range A zero_lt_one]
    exact h
  rw [Metric.continuous_iff]
  intro t ε y
  obtain ⟨_,⟨z,rfl⟩,b⟩ := Metric.mem_closure_iff.mp k (ε/3) (by positivity)
  have c := InfiniteBox.orbit_cont A z zero_lt_one
  obtain ⟨δ,d,u⟩ := Metric.continuous_iff.mp c t (ε/3) (by positivity)
  refine ⟨δ,d,fun s e => ?_⟩
  have q (r) : dist (A.T r x) (A.T r (A.T 1 z)) < ε/3 := by
    rw [dist_eq_norm,← map_sub]
    exact (A.contract _ _).trans_lt (by rw [← dist_eq_norm]; exact b)
  have i := dist_triangle (A.T s x) (A.T s (A.T 1 z)) (A.T t x)
  have j := dist_triangle (A.T s (A.T 1 z)) (A.T t (A.T 1 z)) (A.T t x)
  rw [dist_comm (A.T t (A.T 1 z))] at j
  linarith only [q s,q t,i,j,u s e]

theorem right_limit (x : E) :
    Tendsto (fun t => A.T t x) (𝓝[>] 0) (𝓝 (project A x:E)) := by
  have c := (continuous_on_support A (project A x).property).tendsto 0
  rw [A.start] at c
  refine (c.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t p
  exact propagate_project A p x

theorem at_zero_iff (x : E) :
    ContinuousAt (fun t => A.T t x) 0 ↔ x ∈ support A := by
  refine ⟨fun h => ?_,fun h => (continuous_on_support A h).continuousAt⟩
  have v := tendsto_nhds_unique (right_limit A x) h.continuousWithinAt.tendsto
  rw [A.start] at v
  exact v ▸ (project A x).property

end Transfer

#print axioms Transfer.inner_project
#print axioms Transfer.project_inner
#print axioms Transfer.project_self
#print axioms Transfer.project_mem
#print axioms Transfer.project_short
#print axioms Transfer.propagate_project
#print axioms Transfer.continuous_on_support
#print axioms Transfer.right_limit
#print axioms Transfer.at_zero_iff

end YMCS.Torus.WilsonLoop.Time

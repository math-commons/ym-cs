import LoopTimeMean
/-!
# The reconstructed Hamiltonian is self-adjoint and its kernel is the invariant space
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

lemma mean_converges (x : support A) :
    Tendsto (fun r => average A r (x:E)) (𝓝[>] 0) (𝓝 x) := by
  simpa only [project_self] using average_limit A (x:E)

lemma mean_graph (x : E) (r : ℝ≥0) :
    (average A r x,diff (reduced A) r (project A x)) ∈ (hamiltonian (reduced A)).graph :=
  (domain_iff (reduced A) _ _).mpr (average_energy A x r)

theorem dense_domain : Dense ((hamiltonian (reduced A)).domain : Set (support A)) := by
  intro x
  exact mem_closure_of_tendsto (mean_converges A x) (Eventually.of_forall fun r =>
    LinearPMap.mem_domain_of_mem_graph (mean_graph A x r))

lemma weak_graph (x y : support A) : energyGraph (reduced A) x y ↔
    ∀ (z : E) (r : ℝ≥0), ⟪diff (reduced A) r (project A z),x⟫_ℂ = ⟪average A r z,y⟫_ℂ := by
  refine ⟨fun h z r => graph_symm (reduced A) (average_energy A z r) h,fun h => ?_⟩
  apply (limit_iff (reduced A) _ _).mpr
  refine (mean_converges A y).congr fun t => ?_
  apply ext_inner_left ℂ
  intro z
  have k := h z t
  rw [project_self,diff_symm] at k
  rw [mean_duality,project_self,k]

theorem hamiltonian_selfadjoint : IsSelfAdjoint (hamiltonian (reduced A)) := by
  rw [LinearPMap.isSelfAdjoint_def]
  apply LinearPMap.eq_of_eq_graph
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint (dense_domain A)]
  ext ⟨x,y⟩
  rw [Submodule.mem_adjoint_iff,domain_iff]
  refine ⟨fun h => (weak_graph A x y).mpr fun z r =>
    sub_eq_zero.mp (h _ _ (mean_graph A z r)),fun h u v k => ?_⟩
  exact sub_eq_zero.mpr (graph_symm (reduced A) ((domain_iff _ _ _).mp k) h)

theorem hamiltonian_closed : (hamiltonian (reduced A)).IsClosed :=
  (hamiltonian_selfadjoint A).isClosed

lemma domain_shift {x y : support A} (h : energyGraph (reduced A) x y) (r : ℝ≥0) :
    x - (reduced A).T r x = (r:ℝ) • average A r (y:E) := by
  rw [← mean_identity A h r,diff_apply]
  rcases (show 0 ≤ r from bot_le).eq_or_lt with e|e
  · rw [← e,NNReal.coe_zero,zero_smul,(reduced A).start,sub_self]
  rw [smul_inv_smul₀ (NNReal.coe_pos.mpr e).ne']

lemma domain_lipschitz {x y : support A} (h : energyGraph (reduced A) x y) (r : ℝ≥0) :
    ‖x - (reduced A).T r x‖ ≤ (r:ℝ) * ‖y‖ := by
  rw [domain_shift A h r,norm_smul,Real.norm_eq_abs,abs_of_nonneg (NNReal.coe_nonneg r)]
  exact mul_le_mul_of_nonneg_left
    ((average_short A r (y:E)).trans_eq (congrArg norm (project_self A y))) (by positivity)

theorem kernel_iff (x : support A) :
    energyGraph (reduced A) x 0 ↔ CommonTime.invariant (reduced A) x := by
  refine ⟨fun h t => ?_,fun h => ?_⟩
  · have b := domain_lipschitz A h t
    rw [norm_zero,mul_zero] at b
    exact (sub_eq_zero.mp (norm_le_zero_iff.mp b)).symm
  · unfold CommonTime.invariant at h
    simp [energyGraph,h]

end Transfer

#print axioms Transfer.mean_converges
#print axioms Transfer.mean_graph
#print axioms Transfer.dense_domain
#print axioms Transfer.weak_graph
#print axioms Transfer.hamiltonian_selfadjoint
#print axioms Transfer.hamiltonian_closed
#print axioms Transfer.domain_shift
#print axioms Transfer.domain_lipschitz
#print axioms Transfer.kernel_iff

end YMCS.Torus.WilsonLoop.Time

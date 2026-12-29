import LoopTimeSteklov
/-!
# The positive Hamiltonian graph of a symmetric contraction flow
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

/-- Positive difference quotient, zero for h = 0. -/
def diff (h : ℝ≥0) : E →L[ℂ] E := (h:ℝ)⁻¹ • (ContinuousLinearMap.id ℂ E - A.T h)

lemma diff_apply (h : ℝ≥0) (u : E) :
    diff A h u = (h:ℝ)⁻¹ • (u - A.T h u) := rfl

lemma diff_symm (h : ℝ≥0) (u v : E) : ⟪diff A h u,v⟫_ℂ = ⟪u,diff A h v⟫_ℂ := by
  simp only [diff_apply,← algebraMap_smul ℂ (h:ℝ)⁻¹,RCLike.algebraMap_eq_ofReal,
    inner_smul_real_left,inner_smul_real_right,inner_sub_left,inner_sub_right,A.symm]

lemma diff_nonnegative (h : ℝ≥0) (u : E) : 0 ≤ (⟪u,diff A h u⟫_ℂ).re := by
  rw [diff_apply,← algebraMap_smul ℂ (h:ℝ)⁻¹,RCLike.algebraMap_eq_ofReal,inner_smul_real_right,
    Complex.real_smul,Complex.re_ofReal_mul,inner_sub_right,Complex.sub_re,
    (show (⟪u,u⟫_ℂ).re = ‖u‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) u)]
  refine mul_nonneg (by positivity) (sub_nonneg.mpr ?_)
  rw [pow_two]
  exact (re_inner_le_norm (𝕜 := ℂ) u (A.T h u)).trans
    (mul_le_mul_of_nonneg_left (A.contract h u) (norm_nonneg _))

lemma limit_iff (x y : E) :
    energyGraph A x y ↔ Tendsto (fun h => diff A h x) (𝓝[>] 0) (𝓝 y) := Iff.rfl

lemma graph_symm {x y u v : E} (p : energyGraph A x y) (q : energyGraph A u v) :
    ⟪y,u⟫_ℂ = ⟪x,v⟫_ℂ := by
  have h := (limit_iff A x y).mp p
  have k := (limit_iff A u v).mp q
  refine tendsto_nhds_unique (h.inner (𝕜 := ℂ) (tendsto_const_nhds (x := u)))
    ((tendsto_const_nhds (x := x)).inner k |>.congr fun t => (diff_symm A t x u).symm)

lemma graph_positive {x y : E} (p : energyGraph A x y) : 0 ≤ (⟪x,y⟫_ℂ).re := by
  have h := (limit_iff A x y).mp p
  exact ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp
    ((tendsto_const_nhds (x := x)).inner h)) (Eventually.of_forall fun t => diff_nonnegative A t x)

def energySubspace : Submodule ℂ (E × E) where
  carrier := {p | energyGraph A p.1 p.2}
  zero_mem' := (limit_iff A 0 0).mpr (by simp)
  add_mem' := by
    intro p q hp hq
    apply (limit_iff A (p.1 + q.1) (p.2 + q.2)).mpr
    exact (((limit_iff A _ _).mp hp).add ((limit_iff A _ _).mp hq)).congr
      fun t => (map_add (diff A t) _ _).symm
  smul_mem' := by
    intro c p hp
    apply (limit_iff A (c • p.1) (c • p.2)).mpr
    exact ((tendsto_const_nhds (x := c)).smul ((limit_iff A _ _).mp hp)).congr
      fun t => (map_smul (diff A t) _ _).symm

/-- Strong generator with the positive sign. Self-adjoint on the propagating sector. -/
def hamiltonian : E →ₗ.[ℂ] E := (energySubspace A).toLinearPMap

lemma hamiltonian_graph : (hamiltonian A).graph = energySubspace A := by
  apply Submodule.toLinearPMap_graph_eq
  rintro ⟨x,y⟩ h (rfl : x = 0)
  have k := (limit_iff A 0 y).mp h
  simp only [map_zero] at k
  exact tendsto_nhds_unique k tendsto_const_nhds

lemma domain_iff (x y : E) :
    (x,y) ∈ (hamiltonian A).graph ↔ energyGraph A x y := by
  rw [hamiltonian_graph]
  rfl

lemma hamiltonian_derivative (x : (hamiltonian A).domain) :
    energyGraph A x (hamiltonian A x) := (domain_iff A _ _).mp ((hamiltonian A).mem_graph x)

lemma hamiltonian_positive (x : (hamiltonian A).domain) :
    0 ≤ (⟪(x:E),hamiltonian A x⟫_ℂ).re := graph_positive A (hamiltonian_derivative A x)

end Transfer

#print axioms Transfer.diff_apply
#print axioms Transfer.diff_symm
#print axioms Transfer.diff_nonnegative
#print axioms Transfer.limit_iff
#print axioms Transfer.graph_symm
#print axioms Transfer.graph_positive
#print axioms Transfer.energySubspace
#print axioms Transfer.hamiltonian
#print axioms Transfer.hamiltonian_graph
#print axioms Transfer.domain_iff
#print axioms Transfer.hamiltonian_derivative
#print axioms Transfer.hamiltonian_positive

end YMCS.Torus.WilsonLoop.Time

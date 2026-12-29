import LoopTimeHamiltonian
/-!
# Symmetric average maps and a graph identity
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

lemma interval_inner_left {f : ℝ → E} {r : ℝ} (h : IntervalIntegrable f volume 0 r) (x : E) :
    ⟪∫ t in 0..r, f t,x⟫_ℂ = ∫ t in 0..r, ⟪f t,x⟫_ℂ := by
  let C := Complex.conjCLE.toContinuousLinearMap.comp ((innerSL ℂ x).restrictScalars ℝ)
  have hc (v : E) : C v = ⟪v,x⟫_ℂ := inner_conj_symm (𝕜 := ℂ) v x
  simp only [← hc]
  exact (C.intervalIntegral_comp_comm h).symm

lemma interval_inner_right {f : ℝ → E} {r : ℝ} (h : IntervalIntegrable f volume 0 r) (x : E) :
    ⟪x,∫ t in 0..r, f t⟫_ℂ = ∫ t in 0..r, ⟪x,f t⟫_ℂ :=
  ((innerSL ℂ x).intervalIntegral_comp_comm h).symm

lemma primitive_pair (r : ℝ) (x y : E) :
    ⟪primitive A x r,project A y⟫_ℂ = ⟪project A x,primitive A y r⟫_ℂ := by
  rw [primitive,primitive,interval_inner_left ((orbit_regularity A x).intervalIntegrable _ _),
    interval_inner_right ((orbit_regularity A y).intervalIntegrable _ _)]
  exact intervalIntegral.integral_congr fun t _ => (reduced A).symm _ _ _

lemma average_pair (r : ℝ≥0) (x y : E) :
    ⟪average A r x,project A y⟫_ℂ = ⟪project A x,average A r y⟫_ℂ := by
  simp only [average,← algebraMap_smul ℂ (r:ℝ)⁻¹,RCLike.algebraMap_eq_ofReal,
    inner_smul_real_left,inner_smul_real_right,primitive_pair]

lemma mean_duality (r : ℝ≥0) (x : E) (y : support A) :
    ⟪y,average A r x⟫_ℂ = ⟪average A r (y:E),project A x⟫_ℂ := by
  rw [average_pair,project_self]

def meanMap (r : ℝ≥0) : E →L[ℂ] support A :=
  LinearMap.mkContinuous
    { toFun := average A r
      map_add' := by
        intro x y
        apply ext_inner_left ℂ
        intro z
        rw [inner_add_right,mean_duality,mean_duality,mean_duality,map_add,inner_add_right]
      map_smul' := by
        intro c x
        apply ext_inner_left ℂ
        intro z
        rw [RingHom.id_apply,inner_smul_right,mean_duality,mean_duality,map_smul,inner_smul_right] }
    1 (fun x => ((average_short A r x).trans (project_short A x)).trans_eq (one_mul _).symm)

lemma meanMap_apply (r : ℝ≥0) (x : E) : meanMap A r x = average A r x := rfl

lemma mean_identity {x y : support A} (h : energyGraph (reduced A) x y) (r : ℝ≥0) :
    diff (reduced A) r x = average A r (y:E) := by
  apply ext_inner_left ℂ
  intro z
  rw [← diff_symm,mean_duality,project_self]
  have e := average_energy A (z:E) r
  rw [project_self] at e
  exact graph_symm (reduced A) e h

end Transfer

#print axioms Transfer.interval_inner_left
#print axioms Transfer.interval_inner_right
#print axioms Transfer.primitive_pair
#print axioms Transfer.average_pair
#print axioms Transfer.mean_duality
#print axioms Transfer.meanMap
#print axioms Transfer.meanMap_apply
#print axioms Transfer.mean_identity

end YMCS.Torus.WilsonLoop.Time

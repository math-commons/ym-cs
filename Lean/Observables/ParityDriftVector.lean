import ParityPolarStage
import ParityMatrixRow
/-!
# One low direction and the Riesz vector of the high derivative
-/
set_option autoImplicit false
noncomputable section
open Filter Topology MeasureTheory ProbabilityTheory Finset
open scoped Classical RealInnerProductSpace
namespace YMCS.Curvature.Block.Matching
open InnerProductSpace Jet.Response
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z]
variable {f g : E → ℝ} (H : Z →L[ℝ] E)

def projected (p : QuadPoly f) (x : E) :=
  (InnerProductSpace.toDual ℝ Z).symm ((crossLinear p.1 p.2 x).comp H)

omit [MeasurableSpace Z] [BorelSpace Z] in
lemma projection_pair (p : QuadPoly f) (x : E) (y : Z) :
    ⟪projected H p x,y⟫ = crossTerm f x (H y) := by
  rw [projected,InnerProductSpace.toDual_symm_apply]
  rfl

theorem projected_pair (L : F →L[ℝ] E) (p : QuadPoly f) (q : QuadPoly g) (A : F) :
    (Stage.gaussian L H).pair f g A - (Stage.gaussian L H).pair f g 0 =
      crossTerm g (L A) (H (projected H p (L A))) := by
  let v := projected H p (L A)
  let k := (crossLinear q.1 q.2 (L A)).comp H
  rw [pair_difference L H p.1 p.2 q.1 q.2 A]
  have h := stein (Poly.lin k) v
  simp only [ContinuousLinearMap.fderiv,integral_const,probReal_univ,one_smul] at h
  refine Eq.trans ?_ h
  exact integral_congr_ae (Filter.Eventually.of_forall (fun y => by
    simp only [Average.mixed,zero_add,v,projection_pair]
    exact mul_comm _ _))

namespace Signs
variable {ι : Type} [Fintype ι]
open YMCS.Triple Torus Torus.Vacuum Torus.Vacuum.Slice
local notation "Noise" => PiLp 2 (fun _ : ι => Colour.Triple)

theorem single_norm (v : Noise) {R : ℝ} (r : 0 ≤ R)
    (h : ∀ (y : Noise) (j : ι), (∀ i, i ≠ j → y i = 0) → ‖y j‖ ≤ 1 →
      |⟪v,y⟫| ≤ R) : ‖v.ofLp‖ ≤ R := by
  apply (pi_norm_le_iff_of_nonneg r).mpr
  intro j
  by_cases n : ‖v j‖ = 0
  · exact n.le.trans r
  let w := ‖v j‖⁻¹ • v j
  let y : Noise := PiLp.single 2 j w
  have b := h y j (by intro i t; simp [y,t]) (by simp [y,w,norm_smul,n])
  have e : ⟪v,y⟫ = ‖v j‖ := by
    rw [PiLp.inner_apply]
    rw [sum_eq_single j]
    · simp only [y,PiLp.single_apply,if_true,w,real_inner_smul_right,real_inner_self_eq_norm_sq]
      field_simp
    · intro i _ t
      simp [y,t]
    · simp
  rwa [e,abs_of_nonneg (norm_nonneg _)] at b

#print axioms projection_pair
#print axioms projected_pair
#print axioms single_norm
end Signs
end YMCS.Curvature.Block.Matching
end

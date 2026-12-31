import ParitySignBound
import ParitySignDegree
/-!
# Local derivative tests give an absolute row bound on the noise space
-/
set_option autoImplicit false
noncomputable section
open Filter Topology MeasureTheory ProbabilityTheory Finset
open scoped Classical RealInnerProductSpace
namespace YMCS.Curvature.Block.Matching
open InnerProductSpace Jet.Response
namespace Signs
variable {ι : Type} [Fintype ι]
open YMCS.Triple Torus Torus.Vacuum Torus.Vacuum.Slice
local notation "Noise" => PiLp 2 (fun _ : ι => Colour.Triple)
variable {f : (PiLp 2 (fun _ : ι => Colour.Triple)) → ℝ} {B R : ℝ}

def Rows (f : Noise → ℝ) (R : ℝ) :=
  ∀ (x y : Noise) (j : ι), ‖x.ofLp‖ ≤ 1 →
    (∀ i, i ≠ j → y i = 0) → ‖y j‖ ≤ 1 → |crossTerm f x y| ≤ R

def vector (q : QuadPoly f) (x : Noise) : Noise :=
  (InnerProductSpace.toDual ℝ Noise).symm (crossLinear q.1 q.2 x)

lemma pair (q : QuadPoly f) (x y : Noise) :
    ⟪vector q x,y⟫ = crossTerm f x y := by
  rw [vector,InnerProductSpace.toDual_symm_apply]
  rfl

theorem vector_norm (q : QuadPoly f) (r : 0 ≤ R) (h : Rows f R)
    (x : Noise) (a : ‖x.ofLp‖ ≤ 1) : ‖(vector q x).ofLp‖ ≤ R := by
  apply (pi_norm_le_iff_of_nonneg r).mpr
  intro j
  let v := vector q x
  by_cases n : ‖v j‖ = 0
  · exact n.le.trans r
  let w := ‖v j‖⁻¹ • v j
  let y : Noise := PiLp.single 2 j w
  have b := h x y j a (by intro i t; simp [y,t])
    (by simp [y,w,norm_smul,n])
  have e : ⟪v,y⟫ = ‖v j‖ := by
    rw [PiLp.inner_apply]
    rw [sum_eq_single j]
    · simp only [y,PiLp.single_apply,if_true,w,real_inner_smul_right,real_inner_self_eq_norm_sq]
      field_simp
    · intro i _ t
      simp [y,t]
    · simp
  rw [← pair q,e,abs_of_nonneg (norm_nonneg _)] at b
  exact b

#print axioms pair
#print axioms vector_norm
end Signs
end YMCS.Curvature.Block.Matching
end

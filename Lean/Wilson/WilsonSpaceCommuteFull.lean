import WilsonSpaceCommuteTime
/-!
# The Hankel identity on a dense set implies strong commutation
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset UniformSpace
open scoped Classical Topology ComplexConjugate ComplexOrder InnerProductSpace
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
open YMCS.Marked
variable {W : ℕ → ℕ → ℝ → ℂ}
  {g : JointPositive W} {c : ∀ i j, ContinuousOn (W i j) (Set.Ioo 0 1)}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {φ : Point → E} (u : Represents W g c φ)

open scoped ENNReal
variable {s t θ : ℝ} {p q : ℕ}

variable {A : E ≃ₗᵢ[ℂ] E}

variable [CompleteSpace E]


def realStock (φ : Point → E) := {x : E | ∃ p : ℕ, ∃ t : Date, packet φ p t.val = x}

include u

theorem dense_realStock : Dense (Submodule.span ℂ (realStock φ) : Set E) := by
  refine u.cyclic _ zero_zone ?_
  intro p
  apply tends_position.frequently
  apply Eventually.frequently
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds
    (show (0:ℝ)<1/2 by norm_num) (show (1/2:ℝ)<1 by norm_num))] with t h
  exact ⟨p,⟨t,h⟩,rfl⟩

theorem strong_commutation (h : Hankel φ A) (b : ℝ) (x : E) :
    A (u.evolution b x) = u.evolution b (A x) := by
  have d : ∀ p : ℕ, ∀ t : Date, A (u.evolution b (packet φ p t.val)) =
      u.evolution b (A (packet φ p t.val)) := by
    intro p t
    apply ext_inner_left ℂ
    intro y
    have g : (fun y => ⟪y,A (u.evolution b (packet φ p t.val))⟫_ℂ) =
        fun y => ⟪y,u.evolution b (A (packet φ p t.val))⟫_ℂ := by
      apply Continuous.ext_on (dense_realStock u) (continuous_id.inner continuous_const)
        (continuous_id.inner continuous_const)
      intro z e
      dsimp only [id_eq]
      change z ∈ Submodule.span ℂ (realStock φ) at e
      induction e using Submodule.span_induction with
      | mem z g => obtain ⟨q,s,rfl⟩ := g; exact weak_commutation u h q p s t b
      | zero => simp
      | add _ _ _ _ f j => rw [inner_add_left,inner_add_left,f,j]
      | smul _ _ _ f => rw [inner_smul_left,inner_smul_left,f]
    exact congrFun g y
  have e : (fun y => A (u.evolution b y)) = fun y => u.evolution b (A y) := by
    apply Continuous.ext_on (dense_realStock u) (A.continuous.comp (u.evolution b).continuous)
      ((u.evolution b).continuous.comp A.continuous)
    intro y a
    dsimp only [Function.comp_apply]
    change y ∈ Submodule.span ℂ (realStock φ) at a
    induction a using Submodule.span_induction with
    | mem y g => obtain ⟨p,t,rfl⟩ := g; exact d p t
    | zero => simp
    | add _ _ _ _ f j => rw [map_add,map_add,map_add,map_add,f,j]
    | smul _ _ _ f => rw [map_smul,map_smul,map_smul,map_smul,f]
  exact congrFun e x

#print axioms dense_realStock
#print axioms strong_commutation
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction

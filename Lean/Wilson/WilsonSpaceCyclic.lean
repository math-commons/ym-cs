import WilsonSpaceWeak
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
/-!
# Regularized states at any interior accumulation of dates are total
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


open scoped InnerProductSpace

lemma zone_connected : IsPreconnected zone :=
  ((convex_Ioo (-(1/4):ℝ) (1/4)).linear_preimage Complex.reLm).isPreconnected

include u in
theorem Represents.detect {x : E} (h : ∀ y, ⟪x,φ y⟫_ℂ = 0) : x = 0 := by
  have d : (fun y => ⟪x,y⟫_ℂ) = fun _ => 0 := by
    apply Continuous.ext_on u.total (continuous_const.inner continuous_id) continuous_const
    intro y b
    change ⟪x,y⟫_ℂ = 0
    change y ∈ Submodule.span ℂ (Set.range φ) at b
    induction b using Submodule.span_induction with
    | mem y a => obtain ⟨w,rfl⟩ := a; exact h w
    | zero => exact inner_zero_right x
    | add a b _ _ f g => rw [inner_add_right,f,g,add_zero]
    | smul a b _ f => rw [inner_smul_right,f,mul_zero]
  exact inner_self_eq_zero.mp (congrFun d x)

include u in
theorem Represents.cyclic [CompleteSpace E] (D : Set E) {z : ℂ} (d : z ∈ zone)
    (b : ∀ p, ∃ᶠ w in 𝓝[≠] z, state φ p w ∈ D) :
    Dense (Submodule.span ℂ D : Set E) := by
  let K := Submodule.span ℂ D
  have r : Kᗮ = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    intro x hx
    apply u.detect
    rintro ⟨p,⟨w,e⟩⟩
    have v : Set.EqOn (fun a => ⟪x,state φ p a⟫_ℂ) (fun _ => 0) zone :=
      AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq (u.weak p x)
        analyticOnNhd_const zone_connected d
        ((b p).mono (fun _ y =>
          K.inner_left_of_mem_orthogonal (Submodule.subset_span y) hx))
    change ⟪x,φ (p,⟨w,e⟩)⟫_ℂ = 0
    rw [← state_value (φ:=φ) p e]
    exact v e
  have z₀ := K.topologicalClosure_eq_top_iff.mpr r
  intro y
  change y ∈ K.topologicalClosure
  rw [z₀]
  trivial

#print axioms zone_connected
#print axioms Represents.detect
#print axioms Represents.cyclic
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction

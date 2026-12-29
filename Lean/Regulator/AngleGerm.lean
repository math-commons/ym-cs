import RadialAngle

open Matrix Filter
open scoped Topology
namespace YMCS.Ward.Link
open Torus Torus.Prediction Torus.Vacuum
noncomputable section



open AbsoluteSeries AbsoluteComposition Scalar
variable {M : Shape} (F : Series (Letter M)) (ρ : ℝ)

/-- Equality of the ordinary complex values on real compact links
in a neighborhood of the vacuum. Only small rotations are used. -/
def AngleInvariant : Prop :=
  ∀ᶠ p : Frames M × Field M in 𝓝 (1,1),
    value F (angles ρ (chart ρ (rotate p.1 p.2))) = value F (angles ρ (chart ρ p.2))

variable {F ρ} (hρ : ρ ≠ 0) (localEq : AngleInvariant F ρ)

include hρ localEq

theorem angle_direct (u : Letter M → ℝ) (φ : Column M → ℝ) :
    ∀ᶠ s in Ward.line, value F (angles ρ (s • (u+grad src dst φ + s • err ρ u φ s))) =
      value F (angles ρ (s • u)) := by
  have g : Tendsto (frames φ) (𝓝 0) (𝓝 1) :=
    tendsto_pi_nhds.mpr fun _ => tendsto_curve _
  have e : Tendsto (fun s => ρ*s) Ward.line (𝓝 (0:ℝ)) := by
    simpa only [mul_zero] using approach.const_mul ρ
  have f := (g.prodMk_nhds (near u)).comp e
  filter_upwards [f.eventually localEq,(changed u φ hρ).filter_mono nhdsWithin_le_nhds] with s hs hw
  dsimp only [Function.comp_apply] at hs
  rw [hw,chart_field u hρ] at hs
  exact hs

omit hρ localEq in
lemma perturbed {u : Letter M → ℝ} {V : ℝ → Letter M → ℝ} (h : Tendsto V Ward.line (𝓝 u))
    (ρ : ℝ) : Tendsto (fun s => V s + s • delta ρ s (V s)) Ward.line (𝓝 u) := by
  simpa using h.add (approach.smul (vanished ρ h))

theorem angle_slide : RealSlide F src dst := by
  intro u φ
  let V := fun s => u+grad src dst φ + s • err ρ u φ s
  have h := tendsto_nhdsWithin_of_tendsto_nhds (s := ({(0:ℝ)}ᶜ)) (err_cont u φ ρ).tendsto
  have v : Tendsto V Ward.line (𝓝 (u+grad src dst φ)) := by
    simpa using (tendsto_const_nhds (x := u+grad src dst φ)).add (approach.smul h)
  refine ⟨_,_,perturbed v ρ,perturbed (tendsto_const_nhds (x := u)) ρ,?_⟩
  filter_upwards [angle_direct hρ localEq u φ] with s e
  rw [split,split] at e
  exact e

theorem angle_zero (center : value F 0 = 0) : RealPure F src dst := by
  intro φ
  let V := fun s => grad src dst φ + s • err ρ 0 φ s
  have h := tendsto_nhdsWithin_of_tendsto_nhds (s := ({(0:ℝ)}ᶜ)) (err_cont 0 φ ρ).tendsto
  have v : Tendsto V Ward.line (𝓝 (grad src dst φ)) := by
    simpa using (tendsto_const_nhds (x := grad src dst φ)).add (approach.smul h)
  refine ⟨fun s => err ρ 0 φ s + delta ρ s (V s),err ρ 0 φ 0,?_,?_⟩
  · simpa using h.add (vanished ρ v)
  filter_upwards [angle_direct hρ localEq 0 φ] with s e
  have z : angles ρ (0 : Letter M → ℝ) = 0 := by ext i; simp [angles]
  rw [zero_add,smul_zero,z,center,split,add_assoc] at e
  rw [← smul_add] at e
  exact e

theorem fourth {J : Type*}
    (start : ∀ m, (slots m).card < 2 → entry m F = 0)
    (A : Letter M → Series J) (g : Column M → Series J) :
    Laws F A (grad src dst g) 4 :=
  laws F src dst start (angle_zero hρ localEq (centered start)) (angle_slide hρ localEq) A g

end
end YMCS.Ward.Link

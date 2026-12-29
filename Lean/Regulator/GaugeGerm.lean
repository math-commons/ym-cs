import LinkOrbits

open Matrix Filter
open scoped Topology
namespace YMCS.Ward.Link
open Torus Torus.Prediction Torus.Vacuum
noncomputable section



open AbsoluteSeries AbsoluteComposition Scalar
variable {M : Shape} (F : Series (Letter M)) (ρ : ℝ)

/-- Equality of the ordinary complex values on real compact links
in a neighborhood of the vacuum. Only small rotations are used. -/
def LocalInvariant : Prop :=
  ∀ᶠ p : Frames M × Field M in 𝓝 (1,1),
    value F (chart ρ (rotate p.1 p.2)) = value F (chart ρ p.2)

variable {F ρ} (hρ : ρ ≠ 0) (localEq : LocalInvariant F ρ)

include hρ localEq

theorem direct (u : Letter M → ℝ) (φ : Column M → ℝ) :
    ∀ᶠ s in Ward.line, value F (s • (u+grad src dst φ + s • err ρ u φ s)) =
      value F (s • u) := by
  have g : Tendsto (frames φ) (𝓝 0) (𝓝 1) :=
    tendsto_pi_nhds.mpr fun _ => tendsto_curve _
  have e : Tendsto (fun s => ρ*s) Ward.line (𝓝 (0:ℝ)) := by
    simpa only [mul_zero] using approach.const_mul ρ
  have f := (g.prodMk_nhds (near u)).comp e
  filter_upwards [f.eventually localEq,(changed u φ hρ).filter_mono nhdsWithin_le_nhds] with s hs hw
  dsimp only [Function.comp_apply] at hs
  rw [hw,chart_field u hρ] at hs
  exact hs

theorem slide : RealSlide F src dst := by
  intro u φ
  refine ⟨fun s => u+grad src dst φ + s • err ρ u φ s,fun _ => u,?_,tendsto_const_nhds,direct hρ localEq u φ⟩
  have h := tendsto_nhdsWithin_of_tendsto_nhds (s := ({(0:ℝ)}ᶜ)) (err_cont u φ ρ).tendsto
  simpa using (tendsto_const_nhds (x := u+grad src dst φ)).add (approach.smul h)

theorem zero (center : value F 0 = 0) : RealPure F src dst := by
  intro φ
  refine ⟨err ρ 0 φ,_,tendsto_nhdsWithin_of_tendsto_nhds (err_cont 0 φ ρ).tendsto,?_⟩
  simpa only [zero_add,smul_zero,center] using direct hρ localEq 0 φ

omit localEq hρ in
lemma centered (start : ∀ m, (slots m).card < 2 → entry m F = 0) : value F 0 = 0 := by
  have empty (m : Letter M →₀ ℕ) : entry m F * ∏ z ∈ slots m, ((0 : Letter M → ℝ) z.1 : ℂ) = 0 := by
    rcases Finset.eq_empty_or_nonempty (slots m) with h|⟨j,hj⟩
    · rw [start m (by simp [h]),zero_mul]
    · rw [Finset.prod_eq_zero hj (by simp),mul_zero]
  simp only [value,empty,tsum_zero]

theorem four {J : Type*}
    (start : ∀ m, (slots m).card < 2 → entry m F = 0)
    (A : Letter M → Series J) (g : Column M → Series J) :
    Laws F A (grad src dst g) 4 :=
  laws F src dst start (zero hρ localEq (centered start)) (slide hρ localEq) A g

end
end YMCS.Ward.Link

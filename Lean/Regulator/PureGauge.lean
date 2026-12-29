import CenteredGerm

open Matrix Filter
open scoped Topology
namespace YMCS.Ward.Link
open Torus Torus.Prediction Torus.Vacuum
noncomputable section



open AbsoluteComposition AbsoluteSeries Scalar
variable {M : Shape} {F : Series (Letter M)} {ρ : ℝ}

def OnVacuum (F : Series (Letter M)) (ρ : ℝ) : Prop :=
  ∀ᶠ p : Frames M in 𝓝 1,
    value F (angles ρ (chart ρ (rotate p 1))) = 0

theorem flatTest (h : OnVacuum F ρ) (hρ : ρ ≠ 0) :
    RealPure F src dst := by
  intro φ
  let V := fun s => grad src dst φ + s • err ρ 0 φ s
  have hc := tendsto_nhdsWithin_of_tendsto_nhds (s := ({(0:ℝ)}ᶜ)) (err_cont 0 φ ρ).tendsto
  have v : Tendsto V Ward.line (𝓝 (grad src dst φ)) := by
    simpa using (tendsto_const_nhds (x := grad src dst φ)).add (approach.smul hc)
  refine ⟨fun s => err ρ 0 φ s + delta ρ s (V s),err ρ 0 φ 0,?_,?_⟩
  · simpa using hc.add (vanished ρ v)
  have g : Tendsto (frames φ) (𝓝 0) (𝓝 1) :=
    tendsto_pi_nhds.mpr fun _ => tendsto_curve _
  have e : Tendsto (fun s => ρ*s) Ward.line (𝓝 (0:ℝ)) := by
    simpa only [mul_zero] using approach.const_mul ρ
  filter_upwards [(g.comp e).eventually h,
    (changed 0 φ hρ).filter_mono nhdsWithin_le_nhds] with s hs hw
  have z : field (M := M) 0 (ρ*s) = 1 := funext fun _ => unit_curve _
  rw [Function.comp_apply,← z,hw,zero_add,split,add_assoc,← smul_add] at hs
  exact hs

theorem thirdPower (h : OnVacuum F ρ) (hρ : ρ ≠ 0)
    (start : ∀ m, (slots m).card < 2 → entry m F = 0)
    {J : Type*} (A : Letter M → Series J) (g : Column M → Series J) :
    Laws F A (grad src dst g) 3 := by
  refine ⟨Or.inl rfl,start,?_,fun e => absurd e (by decide)⟩
  apply Scalar.pure
  intro φ
  apply faithful
  rw [subform,map_zero]
  exact second F start _ (Scalar.path F src dst (flatTest h hρ) φ)

end
end YMCS.Ward.Link

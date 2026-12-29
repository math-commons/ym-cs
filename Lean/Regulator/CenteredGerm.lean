import HalfTurn

open Matrix Filter
open scoped Topology
namespace YMCS.Ward.Link
open Torus Torus.Prediction Torus.Vacuum
noncomputable section



open AbsoluteComposition AbsoluteSeries Scalar
variable {M : Shape} (F : Series (Letter M)) (ρ : ℝ)

/-- Equality is only needed near constant rotations and trivial links.
No hypothesis on Taylor coefficients or a complex-valued frame. -/
def Gauge : Prop :=
  ∀ c : SU, ∀ᶠ p : Frames M × Field M in 𝓝 ((fun _ => c),1),
    value F (angles ρ (chart ρ (rotate p.1 p.2))) = value F (angles ρ (chart ρ p.2))

lemma odd (u : Letter M → ℝ) : angles ρ (-u) = -angles ρ u := by
  funext i
  simp [angles,radius]

variable {F ρ} (hρ : ρ ≠ 0) (hg : Gauge F ρ)
include hg hρ
theorem axes : Reversible F := by
  intro j
  let u := Scalar.basis j
  refine ⟨_,perturbed (tendsto_const_nhds (x := u)) ρ,?_⟩
  have e : Tendsto (fun s => ρ*s) Ward.line (𝓝 (0:ℝ)) := by
    simpa only [mul_zero] using approach.const_mul ρ
  have path : Tendsto (fun s => ((fun _ => flip j.2),field u (ρ*s))) Ward.line
      (𝓝 ((fun _ : Site M => flip j.2),1)) :=
    tendsto_const_nhds.prodMk_nhds ((near u).comp e)
  filter_upwards [path.eventually (hg (flip j.2))] with s hs
  dsimp only [u] at hs
  rw [rotate_field,chart_field _ hρ,chart_field _ hρ,smul_neg,odd,split] at hs
  rw [smul_neg]
  exact hs.symm

theorem no_linear (center : value F 0 = 0) :
    ∀ m, (slots m).card < 2 → entry m F = 0 :=
  absent F center (axes hρ hg)

theorem full {J : Type*} (center : value F 0 = 0) (A : Letter M → Series J)
    (g : Column M → Series J) : Laws F A (Scalar.grad src dst g) 4 :=
  fourth hρ (hg 1) (no_linear hρ hg center) A g

end
end YMCS.Ward.Link

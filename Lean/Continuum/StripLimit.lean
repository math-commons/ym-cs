import StripDifference
/-! A sufficient plane correlation estimate when a common strip representation exists and the contribution of excited initial indices vanishes. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

open LimitRank
namespace Strip
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

variable {d : ℕ} {A : ℕ → ℕ × ℕ → ℝ} {E : ℕ → ℕ → ℝ}
  {D : ℕ → ℝ} {G V : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {m u P : ℝ}

structure Transfer (A : ℕ → ℕ × ℕ → ℝ) (E : ℕ → ℕ → ℝ) (d : ℕ)
    (D : ℕ → ℝ) (m : ℝ) (G V : ℕ → ℝ → ℝ) (g : ℝ → ℝ) : Prop where
  split : ∀ᶠ n in atTop, 0 ≤ D n ∧ banded (E n) d (D n) m
  shrink : Tendsto D atTop (𝓝 0)
  nn : ∀ᶠ n in atTop, ∀ i, 0 ≤ A n i
  series : ∀ s : ℝ, 0 ≤ s → ∀ᶠ n in atTop, HasSum (term (A n) (E n) s) (G n s)
  initial : ∀ s : ℝ, 0 ≤ s → ∀ᶠ n in atTop, HasSum (bad (A n) (E n) d s) (V n s)
  discard : ∀ s : ℝ, 0 ≤ s → Tendsto (fun n => V n s) atTop (𝓝 0)
  limit : ∀ s : ℝ, 0 ≤ s → Tendsto (fun n => G n s) atTop (𝓝 (g s))

theorem Transfer.change (h : Transfer A E d D m G V g) (p : 0 ≤ s) (q : s ≤ u) :
    g s - g u ≤ exp (-s*m)*g 0 := by
  have l : Continuous (fun x => bound s u x m) := by unfold bound; fun_prop
  have b := (h.discard s p).add ((l.continuousAt.tendsto.comp h.shrink).mul (h.limit 0 le_rfl))
  simp only [bound,mul_zero,sub_zero,zero_add] at b
  refine le_of_tendsto_of_tendsto ((h.limit s p).sub (h.limit u (p.trans q))) b ?_
  filter_upwards [h.split,h.nn,h.series 0 le_rfl,h.series s p,h.series u (p.trans q),
    h.initial s p] with n a nn i j k v
  have y : HasSum (A n) (G n 0) := by
    rwa [show term (A n) (E n) 0 = A n by funext i; simp [term]] at i
  exact difference nn a.2 p q a.1 y j k v

theorem Transfer.decay (h : Transfer A E d D m G V g) (a : Tendsto g atTop (𝓝 P))
    (p : 0 ≤ s) : g s - P ≤ exp (-s*m)*g 0 := by
  have v := (tendsto_const_nhds (x := g s)).sub a
  exact le_of_tendsto v ((eventually_ge_atTop s).mono fun _ e => h.change p e)

end Strip

end Exterior
end YMCS.Five
end

import WilsonMixedRationals
/-!
# Uniform convergence in the lag argument extends through independent grid rounding
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Profile
open LatticePaths Vacuum
open YMCS.Marked.FiniteLevel.FiveBox SiteCut
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
variable {N M : Shape} {n a : ℕ} {β : ℝ} {k : ℕ}

variable {θ δ t s : ℝ} {I J : Type} {f : Filter I} {g : Filter J}
    {S : I → ℕ} {v : I → ℤ → ℝ} {x y : I → ℤ} {φ : J → I}

open Time YMCS.Marked
variable {N₁ : I → Shape} {b : I → ℝ} {C : ∀ i, ℕ → Spatial (N₁ i)}
    {p q : ℕ} {A : Type} [Fintype A] {G : ℝ → ℂ}

variable (h : MixedData N₁ b k C θ f) (p q : ℕ)


include h

theorem MixedData.close {ε : ℝ} (u : t ∈ Set.Ioo (0:ℝ) 1) (e : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, |s-t| < δ → ∀ p q : ℕ, ∀ x y : I → ℤ,
      Near (span N₁) f x t → Near (span N₁) f y s →
      ∀ᶠ i in f, dist (mix N₁ b k C p q i (x i)) (mix N₁ b k C p q i (y i)) < ε := by
  obtain ⟨m,g,k₀⟩ := select_m (3*modulus θ (pad t)^2) (sq_pos_of_pos e)
  have d := (padding u).1
  refine ⟨pad t/m/2,by positivity,?_⟩
  intro s z p q x y a b₀
  filter_upwards [h.slab p q a b₀ u m g z] with i l
  rw [dist_eq_norm]
  exact lt_of_pow_lt_pow_left₀ _ e.le (l.trans_lt k₀)

theorem MixedData.transfer (a : Near (span N₁) f x t) (u : t ∈ Set.Ioo (0:ℝ) 1)
    {z : ℂ} (r : Tendsto (fun i => mix N₁ b k C p q i (slotAt (span N₁) t i)) f (𝓝 z)) :
    Tendsto (fun i => mix N₁ b k C p q i (x i)) f (𝓝 z) := by
  apply Metric.tendsto_nhds.mpr
  intro ε e
  have d : 0 < ε/2 := by positivity
  obtain ⟨δ,v,g⟩ := h.close u d
  filter_upwards [g t (by simpa using v) p q _ _ a ((h p).prices.samples t),
    Metric.tendsto_nhds.mp r _ d] with i b₀ c
  exact lt_of_le_of_lt (dist_triangle _ _ _)
    ((add_lt_add b₀ c).trans_eq (add_halves _))

#print axioms MixedData.close
#print axioms MixedData.transfer
end YMCS.Torus.WilsonLoop.Profile

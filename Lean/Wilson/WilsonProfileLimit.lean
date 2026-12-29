import WilsonInterior
/-!
# Continuity of the limiting profile and simultaneous extraction for all labels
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

variable {θ δ t s : ℝ} {I J : Type*} {f : Filter I} {g : Filter J}
    {S : I → ℕ} {v : I → ℤ → ℝ} {x y : I → ℤ} {φ : J → I}

variable {G : ℝ → ℝ} (p : Ready θ S v f) (k₀ : Represents S v f G) [NeBot f]


include p k₀ in
theorem Represents.slab (h : t ∈ Set.Ioo (0:ℝ) 1) (j : s ∈ Set.Ioo (0:ℝ) 1)
    (m : ℕ) (g : 0 < m) (u : |s-t| < pad t / m) :
    |G s - G t| ≤ modulus θ (pad t) / m := by
  obtain ⟨d,l,r⟩ := padding h
  have a := p.samples t
  have b := p.samples s
  exact le_of_tendsto (((k₀ s j _ b).sub (k₀ t h _ a)).abs) (p.slab a b d l r m g u)

include p k₀ in
theorem Represents.continuous : ContinuousOn G (Set.Ioo (0:ℝ) 1) := by
  intro t h
  apply Metric.continuousWithinAt_iff.mpr
  intro ε e
  obtain ⟨m,g,u⟩ := select_m (modulus θ (pad t)) e
  have x := (padding h).1
  refine ⟨pad t / m,by positivity,?_⟩
  intro s b w
  rw [Real.dist_eq] at w ⊢
  exact (k₀.slab p h b m g w).trans_lt u

theorem profiles {A : Type*} [Countable A] (S : ℕ → ℕ) (v : A → ℕ → ℤ → ℝ)
    (p : ∀ a, Ready θ S (v a) atTop) :
    ∃ (φ : ℕ → ℕ) (G : A → ℝ → ℝ), StrictMono φ ∧
      ∀ a, Represents (S ∘ φ) (v a ∘ φ) atTop (G a) ∧ ContinuousOn (G a) (Set.Ioo 0 1) := by
  obtain ⟨φ,g,h⟩ := rational_profiles S v p
  choose H k using fun a => extension ((p a).pull g.tendsto_atTop) (h a)
  exact ⟨φ,H,g,fun a => ⟨k a,(k a).continuous ((p a).pull g.tendsto_atTop)⟩⟩

#print axioms Represents.slab
#print axioms Represents.continuous
#print axioms profiles
end YMCS.Torus.WilsonLoop.Profile

import WSignalJoint
/-!
# Uniform finite-time one-step decrease and continuum directed energy in fixed momentum characters
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
namespace BandSignal
open LatticePaths Vacuum Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut YMCS.Marked
open Time.Separation
variable {N : Shape} {k a : ℕ} {β θ γ c δ : ℝ} {u : ℤ}
  (p : Priced N β k a θ)

theorem uniform_momentum :
    ∃ L : ℝ, ∀ l : ℕ+, Odd l.val → 32 ≤ l.val → L < l.val → ∀ k : ℕ,
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ ∃ H : ℕ, ∀ h : ℕ+, H ≤ h.val →
      ∀ θ : ℝ, 0 < θ → θ < 1 →
        ∀ᶠ α : ℝ in 𝓝[>] 0, 10*α ∈ Set.Ioc (0:ℝ) t ∧
          ∀ᶠ z : ℝ in 𝓝[>] 0, 0 < z ∧ Windows l k h t θ z ∧ StableTail l k h θ α z := by
  obtain ⟨L,v⟩ := regimes
  refine ⟨L,?_⟩
  intro l o g b k
  obtain ⟨t,p,s,H,y⟩ := v l o g b k
  refine ⟨t,p,s,H,?_⟩
  intro h j θ a c
  filter_upwards [y h j θ a c] with α d
  refine ⟨d.1,?_⟩
  filter_upwards [d.2] with z e
  exact ⟨e.1,e.2.windows s,joint e.2 d.1⟩

#print axioms uniform_momentum
end BandSignal
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum

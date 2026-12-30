import WSignalLocated
/-!
# A finite signed energy band with positive Wilson mass at every fixed level
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
namespace BandSignal
open LatticePaths Vacuum Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut YMCS.Marked
variable {M : ℕ → Shape} {b : ℕ → ℝ} {k : ℕ} {L : ℕ → ℕ → ℕ} {θ : ℝ} {R : Responses}
    (A : TorusLimit M b k L θ R) (p : ℕ) (m : Index)
    {t c γ : ℝ}

theorem energy_window :
    ∃ L : ℝ, ∀ l : ℕ+, Odd l.val → 32 ≤ l.val → L < l.val → ∀ k : ℕ,
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ ∃ H : ℕ, ∀ h : ℕ+, H ≤ h.val →
      ∀ θ : ℝ, 0 < θ → θ < 1 →
        ∀ᶠ α : ℝ in 𝓝[>] 0, 10*α ∈ Set.Ioc (0:ℝ) t ∧
          ∀ᶠ z : ℝ in 𝓝[>] 0, 0 < z ∧ Windows l k h t θ z ∧ Located l k h θ α z := by
  obtain ⟨L,v⟩ := visible_windows
  refine ⟨L,?_⟩
  intro l o g b k
  obtain ⟨t,p,s,H,y⟩ := v l o g b k
  refine ⟨t,p,s,H,?_⟩
  intro h j θ a c
  filter_upwards [y h j θ a c] with α d
  refine ⟨d.1,?_⟩
  filter_upwards [d.2] with z e
  exact ⟨e.1,e.2.1,locate e.2.2⟩

#print axioms energy_window
end BandSignal
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum

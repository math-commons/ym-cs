import WSignedSpectrum
/-! Subsequential Wilson square correlations with a fixed momentum and nonzero energy differences at every integer level. -/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
open LatticePaths Vacuum Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut YMCS.Marked
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open scoped InnerProductSpace
variable {N : Shape} {k : ℕ}
open Time.Separation
open YMCS.Torus.WilsonLoop.Marked.Ball.Slot.Signal (coupling_grows small_product)
variable {l : ℕ+} {h : ℕ+} {t θ α z : ℝ}

namespace IntegerLevel
open YMCS.Torus.WilsonLoop.Marked.Ball.Slot.Signal (paired mean_invariant rebased_kernel)
variable {β : ℝ} {a b : ℕ} {j : ℤ}

/-- The circumference is fixed after the side fraction. Both are held fixed on refinement.
The signed sharp and Fourier readings in Spectrum come from the same sequence as all separated
positions. The band and its mass floor may depend on the cube and on the selected side. -/
theorem wilson_squares :
    ∃ L : ℝ, ∀ l : ℕ+, Odd l.val → 32 ≤ l.val → L < l.val → ∀ j : ℤ,
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ ∃ H : ℕ, ∀ h : ℕ+, H ≤ h.val →
      ∀ θ : ℝ, 0 < θ → θ < 1 →
        ∀ᶠ α : ℝ in 𝓝[>] 0, 10*α ∈ Set.Ioc (0:ℝ) t ∧
          ∀ᶠ z : ℝ in 𝓝[>] 0, 0 < z ∧
            Spectrum l j h θ α z ∧ ActiveSquare l j.natAbs h θ α z ∧
            BandSignal.StableTail l j.natAbs h θ α z ∧
            ∀ s : ℕ → ℝ, (∀ p, s p ∈ Set.Ioc (0:ℝ) t) →
              ∀ φ : ℕ → ℕ, StrictMono φ →
                ∃ ψ R W C, StrictMono ψ ∧ Joint l j h θ z s (φ ∘ ψ) R W C := by
  obtain ⟨L,v⟩ := regimes
  refine ⟨L,?_⟩
  intro l o g b j
  obtain ⟨t,p,a,H,y⟩ := v l o g b j.natAbs
  refine ⟨t,p,a,H,?_⟩
  intro h i θ q f
  filter_upwards [y h i θ q f] with α d
  refine ⟨d.1,?_⟩
  filter_upwards [d.2] with z e
  have r := BandSignal.joint e.2 d.1
  exact ⟨e.1,spectrum_of_tail r,e.2.active d.1,r,
    fun s u _ w => choose_joint e.2 a s u w⟩

#print axioms wilson_squares

end IntegerLevel
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum

import WSignalTail
/-!
# Repeated appearance of a fixed character certifies its continuum gain at a prescribed date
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

include A in
theorem recurring (h : 0 < c) (l : c < 1/2) (o : Odd (m 0))
    (f : ∃ᶠ i in atTop, early (M i) (b i) k (L i p) c γ m) :
    ActiveMode R p m c c γ := by
  have u : c ∈ Set.Ioo (0:ℝ) 1 := ⟨h,by linarith⟩
  refine ⟨o,(A.continuous p p _ _).sub continuousOn_const,fun _ => curve_pos A p m,c,
    ⟨le_rfl,le_rfl⟩,ge_of_tendsto_of_frequently
      (gain_converges A p m u ((A.tests p).prices.samples c)) (f.mono ?_)⟩
  intro i d
  let j : ℤ := slotAt (span M) c i
  have y : 0 ≤ j := Int.floor_nonneg.mpr (by positivity)
  have z : (j.toNat:ℝ) ≤ c*(M i 2).val := by
    have r : (j.toNat:ℝ) = j := by exact_mod_cast Int.toNat_of_nonneg y
    rw [r]
    exact Int.floor_le _
  have s := (d j.toNat z).1
  rw [Int.toNat_of_nonneg y] at s
  exact s.le

#print axioms recurring
end BandSignal
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum

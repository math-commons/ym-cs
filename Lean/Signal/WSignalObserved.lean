import WSignalCeiling
/-!
# A detected continuum mode carries a quantifiable directed energy component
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

structure Observed (R : Responses) (p : ℕ) (m : Index) (c d γ r w ε : ℝ) : Prop where
  active : ActiveMode R p m c d γ
  law : ∃! μ : FiniteMeasure ℝ, Laplace μ (transform R p m)
  lower : ∀ μ : FiniteMeasure ℝ, Laplace μ (transform R p m) → ε ≤ mass μ r w

include A in
theorem observed {d : ℝ} (h : 0 < c) (l : d ≤ 1/2) (e : 0 < γ)
    (u : ActiveMode R p m c d γ) :
    Observed R p m c d γ (bottom γ (ceiling θ c)) (top c γ (ceiling θ c))
      (minimum c γ (ceiling θ c)) := by
  refine ⟨u,wave_law A p m,?_⟩
  intro μ q
  obtain ⟨t,⟨y,z⟩,g⟩ := u.2.2.2
  obtain ⟨a,b⟩ := ceiling_moments A p m h (y.trans (z.trans l))
  apply directed h e ceiling_pos y (z.trans l) q a b
  rw [transform,transform,show (1:ℝ)/2+(t-1/2) = t by ring,add_zero]
  exact g

#print axioms Observed
#print axioms observed
end BandSignal
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum

import WSignalReflect
import WSignalSlope
/-!
# The selected Fourier character and its opposite obey a common signed energy estimate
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

variable {d r w ε : ℝ}

structure DirectedMode (R : Responses) (p : ℕ) (m : Index) (c d γ r w ε : ℝ) : Prop where
  chosen : Observed R p m c d γ r w ε
  opposite : ∃! ν : FiniteMeasure ℝ, Laplace ν (transform R p (-m))
  reflection : ∀ μ ν : FiniteMeasure ℝ, Laplace μ (transform R p m) →
    Laplace ν (transform R p (-m)) →
    ν = μ.map (fun x => -x) ∧ ε ≤ (ν : Measure ℝ).real (Set.Ioo r w)
  analytic : AnalyticOnNhd ℝ (transform R p m) interval
  lower : ∀ (n : ℕ) (s : ℝ), s ∈ interval →
    ε * (r^(2*n)*Real.exp (-w/2)) ≤ iteratedDeriv (2*n) (transform R p m) s
  convex : ∀ n : ℕ, StrictConvexOn ℝ interval (iteratedDeriv (2*n) (transform R p m))
  early : ∀ t : ℝ, 0 < t → t ≤ c →
    γ ≤ increase R p m t ∧ deriv (transform R p m) (t-1/2) < -2*γ

include A in
theorem describe (u : Observed R p m c d γ r w ε)
    (a : 0 < r) (l : d < 1/2) (e : 0 < γ) (v : 0 < ε) :
    DirectedMode R p m c d γ r w ε := by
  obtain ⟨μ,z,_⟩ := u.law
  have b := u.lower μ z
  have f := strict a z (v.trans_le b)
  refine ⟨u,wave_law A p (-m),?_,z.analytic,?_,f,?_⟩
  · intro μ ν q y
    have j := y.unique (flip A p m μ q)
    refine ⟨j,?_⟩
    rw [j,reflected]
    exact u.lower μ q
  · intro n s h
    exact (mul_le_mul_of_nonneg_right b (by positivity)).trans (even_moment a h z n)
  intro t t₀ tc
  obtain ⟨x,⟨xc,xd⟩,g⟩ := u.active.2.2.2
  have fv : ConvexOn ℝ interval (transform R p m) := by
    simpa using (f 0).convexOn
  have y : γ ≤ transform R p m (x-1/2)-transform R p m 0 := by
    rwa [transform,transform,show (1:ℝ)/2+(x-1/2) = x by ring,add_zero]
  obtain ⟨i,j⟩ := before fv z.analytic e t₀ (tc.trans xc) (xd.trans_lt l) y
  rw [transform,transform,show (1:ℝ)/2+(t-1/2) = t by ring,add_zero] at i
  exact ⟨i,j⟩

#print axioms DirectedMode
#print axioms describe
end BandSignal
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum

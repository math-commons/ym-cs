import WSignedDomination
/-! Summing the fixed-mode laws gives a finite positive submeasure of the sharp law. -/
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

namespace SpectralOrder
open BandSignal
variable {M : ℕ → Shape} {b : ℕ → ℝ} {L : ℕ → ℕ → ℕ} {R : Responses}
    {G : ℝ → ℝ} {p : ℕ} (A : TorusLimit M b k L θ R)
    (g : Profile.Represents (span M) (Profile.curve M b k (fun i => boxSquare (M i) (L i p)))
      atTop G)
    (f : RefinesSpace M)

open ProbabilityTheory
variable {μ : FiniteMeasure ℝ} {ν : Index → FiniteMeasure ℝ}
    (d : Laplace μ (axis G)) (v : ∀ m, Laplace (ν m) (transform R p m))

def resolved (R : Responses) (p : ℕ) (t : ℝ) := ∑' m, (curve R p m t).re

include A f g d v in
theorem sum_law :
    ∃ σ : FiniteMeasure ℝ, (σ : Measure ℝ) = Measure.sum (fun m => (ν m : Measure ℝ)) ∧
      (σ : Measure ℝ) ≤ (μ : Measure ℝ) ∧
      Laplace σ (fun s => resolved R p (1/2+s)) ∧
      ∀ t ∈ Set.Ioo (0:ℝ) 1, HasSum (fun m => (curve R p m t).re) (resolved R p t) := by
  have y := dominate A g f d v
  let σ := Measure.sum (fun m => (ν m : Measure ℝ))
  have b (s : ℝ) (h : s ∈ interval) : Integrable (fun x => Real.exp (s*x)) σ :=
    (show Integrable (fun x => Real.exp (s*x)) (μ:Measure ℝ) from d.moments h).mono_measure y
  have q (s : ℝ) (h : s ∈ interval) :
      HasSum (fun m => (curve R p m (1/2+s)).re) (mgf id σ s) := by
    have e (m : Index) : (curve R p m (1/2+s)).re = mgf id (ν m:Measure ℝ) s :=
      ((v m).represents s h).symm
    simp_rw [e]
    exact hasSum_integral_measure (b s h)
  refine ⟨⟨σ,⟨(y Set.univ).trans_lt (measure_lt_top _ _)⟩⟩,rfl,y,
    ⟨fun _ h => b _ h,fun _ h => (q _ h).tsum_eq.symm⟩,?_⟩
  intro t h
  have e := q (t-1/2) ⟨by linarith [h.1],by linarith [h.2]⟩
  rw [add_sub_cancel] at e
  exact e.summable.hasSum

#print axioms sum_law
end SpectralOrder

end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum

import WSignedSum
/-! One positive measure represents any difference between the sharp and resolved correlations. -/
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

def deficit (G : ℝ → ℝ) (R : Responses) (p : ℕ) (s : ℝ) :=
  axis G s - resolved R p (1/2+s)

variable {μ σ : FiniteMeasure ℝ}
    (d : Laplace μ (axis G)) (v : Laplace σ (fun s => resolved R p (1/2+s)))

include d v in
theorem difference (e : (σ : Measure ℝ) ≤ (μ : Measure ℝ)) :
    ∃ ρ : FiniteMeasure ℝ, μ = ρ + σ ∧ Laplace ρ (deficit G R p) := by
  have h : (μ : Measure ℝ) = (μ : Measure ℝ) - σ + σ := (Measure.sub_add_cancel_of_le e).symm
  have a : (μ : Measure ℝ) - σ ≤ (μ : Measure ℝ) := Measure.sub_le
  let ρ : FiniteMeasure ℝ := ⟨(μ : Measure ℝ) - σ,⟨(a Set.univ).trans_lt (measure_lt_top _ _)⟩⟩
  have b (s : ℝ) (g : s ∈ interval) : Integrable (fun x => Real.exp (s*x)) (ρ:Measure ℝ) :=
    (show Integrable (fun x => Real.exp (s*x)) (μ:Measure ℝ) from d.moments g).mono_measure a
  refine ⟨ρ,FiniteMeasure.toMeasure_injective h,fun _ y => b _ y,?_⟩
  intro s y
  dsimp only [deficit]
  erw [← d.represents _ y,← v.represents _ y,mgf,mgf,mgf,h,
    integral_add_measure (b s y) (v.moments y),add_sub_cancel_right]
  rfl

include A f g in
theorem spectral_deficit :
    ∃! ρ : FiniteMeasure ℝ, Laplace ρ (deficit G R p) := by
  obtain ⟨μ,j,_⟩ := point_law A g
  choose ν e using fun m => (wave_law A p m).exists
  obtain ⟨σ,_,y,b,_⟩ := sum_law A g f j e
  obtain ⟨ρ,_,h⟩ := difference j b y
  exact ⟨ρ,h,fun _ w => w.unique h⟩

#print axioms spectral_deficit
end SpectralOrder

end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum

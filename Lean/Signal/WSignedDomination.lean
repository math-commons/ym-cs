import WSignedRemainder
import WilsonArrayPlus
/-! The sharp law dominates the sum of all fixed physical momentum laws as measures. -/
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

def axis (G : ℝ → ℝ) (s : ℝ) := G (1/2+s)-1

variable {μ : FiniteMeasure ℝ} {ν : Index → FiniteMeasure ℝ}
    (d : Laplace μ (axis G)) (v : ∀ m, Laplace (ν m) (transform R p m))

include A g in
theorem point_law : ∃! μ : FiniteMeasure ℝ, Laplace μ (axis G) := by
  have i := (A.tests p).interior g
  obtain ⟨μ,j⟩ := (show Valid G from ⟨i.continuous,i.centered⟩).laplace
  exact ⟨μ,j,fun _ e => e.unique j⟩

include A g f d v in
theorem split_finite (S : Finset Index) :
    ∃ ρ : FiniteMeasure ℝ, μ = ρ + ∑ m ∈ S, ν m ∧
      Laplace ρ (axis (remainder G R p S)) := by
  obtain ⟨ρ,u⟩ := (positive A g f S).laplace
  have y : Laplace (∑ m ∈ S, ν m) (fun s => ∑ m ∈ S, transform R p m s) := by
    simpa using Laplace.weighted v (fun _ => 1) S
  refine ⟨ρ,d.unique ((u.plus y).congr ?_),u⟩
  intro s _
  simp only [remainder,axis,transform]
  ring

include A g f d v in
theorem dominate :
    Measure.sum (fun m => (ν m : Measure ℝ)) ≤ (μ : Measure ℝ) := by
  refine Measure.le_iff.mpr ?_
  intro B h
  rw [Measure.sum_apply _ h]
  refine ENNReal.summable.tsum_le_of_sum_le (fun S => ?_)
  obtain ⟨ρ,e,_⟩ := split_finite A g f d v S
  rw [e,FiniteMeasure.toMeasure_add,Measure.add_apply,FiniteMeasure.toMeasure_sum,
    Measure.coe_finsetSum,Finset.sum_apply]
  exact le_add_self

#print axioms point_law
#print axioms split_finite
#print axioms dominate
end SpectralOrder

end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum

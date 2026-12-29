import WilsonSpaceTailWeight
/-!
# Localized Haar tests detect the value at the origin
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset UniformSpace
open scoped Classical Topology ComplexConjugate ComplexOrder InnerProductSpace
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
open YMCS.Marked


open LatticePaths Vacuum
open YMCS.Marked.FiniteLevel.FiveBox SiteCut
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open Bridge Time

variable {N : Shape}


namespace Bump

variable {H : Area → ℝ} (h : Continuous H)

def cost (f : Bump) (H : Area → ℝ) : ℝ := ∫ y, f.fn y * H y ∂areaLaw

include h

theorem cost_low {δ : ℝ} (d : H 0 < δ) :
    ∃ f : Bump, 0 < f.mass ∧ f.cost H ≤ f.mass * δ := by
  obtain ⟨f,p,z⟩ := near (h.continuousAt.preimage_mem_nhds (Iio_mem_nhds d))
  refine ⟨f,p,?_⟩
  rw [cost,mass,← integral_mul_const]
  refine integral_mono
    ((f.cont.mul h).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((f.cont.mul continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ?_
  intro y
  by_cases a : H y < δ
  · exact mul_le_mul_of_nonneg_left a.le (f.nonneg y)
  simp [z y a]

theorem cost_high {δ : ℝ} (d : δ < H 0) {V : Set Area} (e : V ∈ 𝓝 (0:Area)) :
    ∃ f : Bump, 0 < f.mass ∧ f.mass * δ ≤ f.cost H ∧ (∀ x, -x ∉ V → f.fn x = 0) := by
  have l : {x : Area | -x ∈ V} ∈ 𝓝 0 :=
    (show Continuous (fun x : Area => -x) from continuous_neg).continuousAt.preimage_mem_nhds (by simpa only [neg_zero] using e)
  obtain ⟨f,p,z⟩ := near (inter_mem (h.continuousAt.preimage_mem_nhds (Ioi_mem_nhds d)) l)
  refine ⟨f,p,?_,fun y b => z y (fun a => b a.2)⟩
  rw [cost,mass,← integral_mul_const]
  refine integral_mono
    ((f.cont.mul continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((f.cont.mul h).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ?_
  intro y
  by_cases a : δ < H y
  · exact mul_le_mul_of_nonneg_left a.le (f.nonneg y)
  simp [z y (fun v => a v.1)]

#print axioms cost_low
#print axioms cost_high

end Bump
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction

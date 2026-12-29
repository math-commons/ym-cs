import WilsonSpaceTailLocal
/-!
# Normalized spatial windows supported near a given neighborhood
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


structure Bump where
  fn : Area → ℝ
  cont : Continuous fn
  nonneg : ∀ y, 0 ≤ fn y
  upper : ∀ y, fn y ≤ 1

namespace Bump

def window (f : Bump) : Window :=
  ⟨⟨fun x => (f.fn x:ℂ),Complex.continuous_ofReal.comp f.cont⟩, by
    apply (ContinuousMap.norm_le _ zero_le_one).mpr
    intro x
    change ‖(f.fn x:ℂ)‖ ≤ 1
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (f.nonneg _)]
    exact f.upper _⟩

def mass (f : Bump) : ℝ := ∫ x, f.fn x ∂areaLaw

theorem near {V : Set Area} (v : V ∈ 𝓝 (0:Area)) :
    ∃ f : Bump, 0 < f.mass ∧ ∀ y, y ∉ V → f.fn y = 0 := by
  obtain ⟨δ,d,b⟩ := Metric.mem_nhds_iff.mp v
  let f : Bump := ⟨fun y => max 0 (1-dist y 0/δ), by fun_prop,
    fun _ => le_max_left _ _,fun y => max_le zero_le_one
      (sub_le_self _ (div_nonneg dist_nonneg d.le))⟩
  refine ⟨f,f.cont.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (HasCompactSupport.of_compactSpace _) f.nonneg (x:=0) ?_,?_⟩
  · simp [f]
  intro y h
  have l := le_of_not_gt (fun c : dist y 0 < δ => h (b c))
  exact max_eq_left (sub_nonpos.mpr ((one_le_div d).mpr l))

#print axioms window
#print axioms near

end Bump
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction

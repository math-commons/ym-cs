import CloverShellSmoothPrice
import CloverShellLayoutIdentity
/-! Transverse translations commute with the sewn copy, including the reflected links. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Bridge.Chart
namespace Unpaired
variable {ι : Type*} {F : Filter ι} {o : ι → Mesh 1}
variable {r i : ℕ} {L : Period} {δ : ℝ}
variable {s m d b j : ℕ} {B C D t u v : ℝ} {f : Probe}
variable {P : Probe → ℕ → ℝ → Prop}
variable {a₀ : Index}

lemma travel_view (h : a₀ 2 = 0) (r j : ℕ) (b : Bool) (U : Input) :
    travel a₀ (view r j b 2 U) = view r j b 2 (travel a₀ U) := by
  funext z
  have g : atRow r j b 2 (a₀+z.1) z.2 = a₀ + atRow r j b 2 z.1 z.2 := by
    funext d
    by_cases e : d = 2
    · subst d; simp [atRow,h]
    simp [atRow,e]
  simp only [view,travel,g]

lemma carry_expand (h : a₀ 2 = 0) (r i : ℕ) (f : Probe) :
    expand r 2 i (carried a₀ f) = carried a₀ (expand r 2 i f) := by
  apply same
  intro U
  simp only [expand,carried,Torus.Bridge.Strip.Mask.pull,travel_view h]

lemma readout_carried (β : ℝ) (k : ℤ) (N : Shape) (a : Index) (f : Probe) :
    readout β k N (carried a f) = readout β k N f := by
  let v := locate N a
  have m := slide_law v
  have eq : expectation β k (fun U : Field N => (f.f (input U):ℂ)) =
      expectation β k (fun U : Field N => (f.f (input (slide v U)):ℂ)) := by
    unfold expectation
    congr 1
    conv_lhs =>
      rw [← m.map_eq,integral_map m.measurable.aemeasurable (by
        rw [m.map_eq]
        exact ((density_continuous β k).measurable.mul
          (Complex.continuous_ofReal.measurable.comp (query N f).meas)).aestronglyMeasurable)]
    simp only [density_slide]
  rw [readout,readout,eq]
  simp only [carried,Torus.Bridge.Strip.Mask.pull,travel_field,v]
end Unpaired

end YMCS.Marked.Shell
end

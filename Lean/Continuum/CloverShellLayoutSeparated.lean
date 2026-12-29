import CloverShellLayoutCoordinates
/-! Every separated moving observation eventually has an injective assignment to complete cells. -/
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

def Divided (i : ℕ) (x : Fin n → Site N) :=
  ∃ z v u, Aligned i x z v u ∧ Function.Injective v

theorem divide {X : Samples n} (h : X ∈ separated n) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ o : Observation 1 n in approach fieldNode X,
      Divided (blocks δ o.grid) o.node := by
  obtain ⟨δ,p,q⟩ := plenty h.1 n
  obtain ⟨η,t,u⟩ := positive_spacing h
  have y : 0 < (width n:ℝ) := by unfold width; positivity
  refine ⟨δ,p,?_⟩
  filter_upwards [(grid_tends X).eventually q,spaced_far u t,
    (grid_tends X).eventually (fine_eventually h.1 (by positivity : 0 < 8*η/(width n:ℝ)))]
    with o a b c
  obtain ⟨z,v,w,e⟩ := aligned_exists o.node a
  refine ⟨z,v,w,e,fun j k l => ?_⟩
  by_contra d
  apply b j k d
  simpa only [mul_div_cancel₀ _ y.ne'] using collision e c l

end Unpaired

end YMCS.Marked.Shell
end

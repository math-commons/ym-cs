import CloverShellOpWeight
/-! Push replicas through the remaining directions, keeping the leaf test and the complete order of the earlier reflections. -/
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

def pushed (r i : ℕ) (e : Axis) (P : Probe → ℕ → ℝ → Prop) (g : Probe) (n : ℕ) (t : ℝ) :=
  ∃ f, P f n t ∧ g = expand r e i f

lemma push_one (a : Across first r i m (Across (Equiv.refl Axis) r i s P) f n t) :
    Across first r i m (Across (Equiv.refl Axis) r i s (pushed r i 1 P))
      (expand r 1 i f) n t := by
  refine a.lift (by decide : first 1 ≠ 2) fun g j y v => ?_
  refine v.lift (by decide : (Equiv.refl Axis) 1 ≠ 2) fun u _ _ w => ?_
  exact ⟨u,w,rfl⟩

lemma push_zero (a : Across (Equiv.refl Axis) r i s P f n t) :
    Across (Equiv.refl Axis) r i s (pushed r i 0 P) (expand r 0 i f) n t := by
  refine a.lift (by decide : (Equiv.refl Axis) 0 ≠ 2) fun u _ _ w => ?_
  exact ⟨u,w,rfl⟩

end Unpaired

end YMCS.Marked.Shell
end

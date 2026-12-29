import CloverShellLayoutGap
/-! Simultaneous placement in a periodic direction with a spare slice after all complete comparison cells. -/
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

def reserve (n i : ℕ) := 8*n + width n + 2*i + 1

theorem cut_axis [NeZero s] (x : Fin n → ZMod s) (w : (n+1)*reserve n i ≤ s) :
    ∃ (z : ZMod s) (v u : Fin n → ℕ), ∀ j,
      x j + z = ((width n * v j + u j : ℕ) : ZMod s) ∧ u j+8 ≤ width n ∧
      width n * (v j+1) + 2*i < s := by
  obtain ⟨k,h,a,q⟩ := gap (by unfold reserve; omega) w (fun d => (x d).val)
  choose y b c using fun j => cut_gap (x j).val k h (x j).val_lt (q j) a
  obtain ⟨p,t,v,u,l⟩ := fit_cells y
  refine ⟨(p:ZMod s)-k,v,u,fun j => ⟨?_,(l j).2,?_⟩⟩
  · rw [← (l j).1,Nat.cast_add,c,ZMod.natCast_zmod_val]
    abel
  have e := b j
  have d := (l j).1
  rw [Nat.mul_add,Nat.mul_one]
  unfold reserve at e
  omega

end Unpaired

end YMCS.Marked.Shell
end

import CloverShellCoarseRaw
/-! Lengthen the last coordinate without changing spacing, the reference, or the two other sides. -/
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

def stretch (q : Mesh 1) (j : ℕ) : Mesh 1 :=
  { q with sides := fun d => ⟨(q.sides d).val + if d = 2 then j else 0,
      by have := (q.sides d).pos; omega⟩
           counts := fun d => (q.counts d).trans (Nat.le_add_right _ _) }

lemma stretch_len (q : Mesh 1) (j : ℕ) (d : Axis) :
    ((stretch q j).sides d).val = (q.sides d).val + if d = 2 then j else 0 := rfl

lemma stretch_room {q : Mesh 1} {v w : Fin n → Index}
    (a : RoomAt i q v w) (j : ℕ) : RoomAt i (stretch q j) v w := by
  obtain ⟨a,c,d,e,f⟩ := a
  simp only [RoomAt,stretch_len,show (0:Axis) ≠ 2 by decide,show (1:Axis) ≠ 2 by decide,
    if_false,if_true,add_zero]
  exact ⟨by omega,c,d,e,fun k => by have := f k; omega⟩

lemma stretch_signal (q : Mesh 1) (j l : ℕ) (v w : Fin n → Index) (p : Fin n → Label) :
    boxSignal (stretch q j) l v w p = boxSignal q l v w p := by
  simp only [boxSignal,stretch_len,show (0:Axis) ≠ 2 by decide,show (1:Axis) ≠ 2 by decide,
    if_false,add_zero]
  rfl
end Unpaired

end YMCS.Marked.Shell
end

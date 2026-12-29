import CloverShellCoarseBoxes
import CloverShellLayoutReserve
/-! Choose simultaneous empty intervals with room for all three reflected strip estimates. -/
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
theorem spare_width (h : L ∈ sizes) (n : ℕ) : ∃ δ : ℝ, 0 < δ ∧
    ∀ᶠ o : Mesh 1 in approach thermalNode L, ∀ t : Axis,
      (n+1)*reserve n (2*blocks δ o) ≤ (o.sides t).val := by
  let A := 8*n+width n+5
  obtain ⟨δ,p,v⟩ := fits_arm h ((n+1)*A)
  refine ⟨δ,p,?_⟩
  filter_upwards [v] with o b t
  refine le_trans ?_ (b t)
  have u := blocks_pos δ o
  have q : reserve n (2*blocks δ o) ≤ A * blocks δ o := by
    unfold reserve A
    nlinarith [Nat.mul_le_mul_left (8*n+width n+1) u]
  refine (Nat.mul_le_mul_left _ q).trans ?_
  unfold span
  nlinarith [Nat.zero_le ((n+1)*A*blocks δ o)]

def RoomAt (i : ℕ) (q : Mesh 1) (v w : Fin n → Index) :=
  8+i ≤ (q.sides 2).val ∧
  FitsBox i (q.sides 0).val (q.sides 1).val ((q.sides 2).val-i) v w

lemma aligned_room {q : Mesh 1} {x : Fin n → Site q.sides} {b : Site q.sides}
    {v w : Fin n → Index} (u : Aligned i x b v w) (p : 0 < n) : RoomAt i q v w := by
  have a := (u ⟨0,p⟩ 2).2.2
  have c : 8 ≤ width n*(v ⟨0,p⟩ 2+1) := by
    unfold width
    nlinarith
  refine ⟨by omega,fun j d => (u j d).2.1,fun j => (u j 0).2.2,fun j => (u j 1).2.2,?_⟩
  intro j
  have := (u j 2).2.2
  omega
end Unpaired

end YMCS.Marked.Shell
end

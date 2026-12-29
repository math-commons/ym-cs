import CloverShellLayoutClose
/-! Coordinates of all marks after a common translation into cells, with any collisions confined to microscopic distances. -/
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

def Aligned (i : ℕ) (x : Fin n → Site N) (z : Site N) (v u : Fin n → Index) :=
  ∀ j d, x j d + z d = ((width n * v j d + u j d : ℕ) : ZMod (N d).val) ∧
    u j d+8 ≤ width n ∧ width n * (v j d+1) + 2*i < (N d).val

lemma aligned_exists (x : Fin n → Site N) (a : ∀ d, (n+1)*reserve n i ≤ (N d).val) :
    ∃ z v u, Aligned i x z v u := by
  choose z v u y using fun d => cut_axis (fun j => x j d) (a d)
  exact ⟨z,fun j d => v d j,fun j d => u d j,fun j d => y d j⟩

lemma collision {x : Fin n → Site N} {z : Site N} {v u : Fin n → Index}
    (a : Aligned i x z v u) (b : Fine N δ) {p q : Fin n} (c : v p = v q) :
    Near ((width n:ℝ)*δ) (x p) (x q) := by
  refine local_near (u:=u p) (v:=u q) b (fun d => by have := (a p d).2.1; omega)
    (fun d => by have := (a q d).2.1; omega) ?_
  intro d
  have l := (a p d).1
  have r := (a q d).1
  rw [c,Nat.cast_add] at l
  rw [Nat.cast_add] at r
  rw [eq_sub_iff_add_eq.mpr l,eq_sub_iff_add_eq.mpr r]
  abel

end Unpaired

end YMCS.Marked.Shell
end

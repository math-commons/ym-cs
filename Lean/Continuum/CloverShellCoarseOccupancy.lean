import CloverShellCoarseAssembly
/-! The row estimate charges each mark, with no exclusion condition inside a time strip. -/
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
variable {S₀ : Finset (Fin n)} {u : Fin n → Probe} {z : Fin n → ℝ}
variable {v w : Fin n → Index} {h l : ℕ}

def FitsBox (i m b s : ℕ) (v w : Fin n → Index) :=
  (∀ j d, w j d+8 ≤ width n) ∧
  (∀ j, width n*(v j 0+1)+2*i < m) ∧
  (∀ j, width n*(v j 1+1)+2*i < b) ∧
  (∀ j, width n*(v j 2+1) < s)

def groupProbe (v w : Fin n → Index) (p : Fin n → Label) (a : Fin n → Choices β) :=
  together univ (distribute (radius n) v (fun j => carried (w j) (pick β (p j) (a j))))

theorem occupied (g : 0 < β) (t : 0 < i) (q : PlanePrice β l n i m b B)
    (h : 0 < n) (a₀ : 0 < s) (e : FitsBox i m b s v w)
    (p : Fin n → Label) (a : Fin n → Choices β) :
    Segment (radius n) s (Charged β l m b i B (radius n)) (groupProbe v w p a)
      n (levelsOf a / n) := by
  let y := fun j => carried (w j) (pick β (p j) (a j))
  have c (j : Fin n) (d : Axis) : block (radius n) d (y j) := by
    apply carry_block ((good_pick g (p j) t (a j)).1 d)
    have := e.1 j d
    have := exact_width n
    omega
  rw [levelsOf,sum_div]
  refine segment_sheets (v:=v) (u:=y) (z:=fun j => heightAt (a j)/n) a₀
    (fun j => by rw [exact_width]; exact e.2.2.2 j) ?_
  intro A u
  have d := sheet_block (v:=v) (S₀:=A) c
  refine ⟨d,q _ _ _ d (card_pos.mpr u) (sheet_plate (i:=i) (r:=radius n) u
    (fun j => by rw [exact_width]; exact e.2.1 j)
    (fun j => by rw [exact_width]; exact e.2.2.1 j) c ?_)⟩
  exact fun _ r => hit_peak g h r (fun j => nonnegative_height (a j))
    (fun j => lit_pick g (p j) t (a j) (w j) n)
end Unpaired

end YMCS.Marked.Shell
end

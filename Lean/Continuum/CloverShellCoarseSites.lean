import CloverShellCoarseOccupiedWindow
/-! Evaluate a configuration presented by block coordinates at its exact periodic lattice sites. -/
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

def inBoxes (N : Shape) (v w : Fin n → Index) : Fin n → Site N :=
  fun j => locate N (fun d => width n * v j d+w j d) + pivot N

lemma sample_boxes (N : Shape) (p : Fin n → Label) (a : Fin n → Choices β) :
    sample N (groupProbe v w p a) = strand p (inBoxes N v w) a := by
  funext U
  simp only [groupProbe,sample,together,Complex.ofReal_prod,distributed,exact_width,
    strand,inBoxes,placed,add_sub_cancel_right]
  simp only [carried,Torus.Bridge.Strip.Mask.pull,travel_field]

lemma boxes_equal {x : Fin n → Site N} {b : Site N} (a : Aligned i x b v w) :
    inBoxes N v w = fun j => x j + (b + pivot N) := by
  funext j
  rw [inBoxes,← add_assoc]
  exact congrArg (· + pivot N) (show locate N (fun d => width n * v j d+w j d) = x j+b from
    funext fun d => (a j d).1.symm)
end Unpaired

end YMCS.Marked.Shell
end

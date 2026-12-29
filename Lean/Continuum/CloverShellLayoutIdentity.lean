import CloverShellLayoutBox
/-! Match the arranged product exactly with the original periodic lattice samples after a common translation. -/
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
variable {S A : Finset (Fin n)} {u : Fin n → Probe} {z : Fin n → ℝ} {x : Fin n → ℕ}
variable {e : Axis} {π : Perm}

def locate (N : Shape) (a : Index) : Site N := fun d => (a d : ZMod (N d).val)

lemma travel_field (U : Field N) (a : Index) :
    travel a (input U) = input (slide (locate N a) U) := by
  funext z
  simp only [travel,input,slide]
  refine congrArg (fun x => U (x,z.2)) ?_
  change (fun t => ((a+z.1) t : ZMod (N t).val)) =
    (fun t => (z.1 t : ZMod (N t).val)) + locate N a
  funext d
  simp [locate,add_comm]

lemma distributed (r : ℕ) (v w : Fin n → Index) (u : Fin n → Probe) (p : Fin n) :
    distribute r v (fun j => carried (w j) (u j)) p =
      carried (fun d => (r+1)*v p d+w p d) (u p) := by
  simp only [distribute,march,walk,joined]
  congr 1
  funext d
  fin_cases d <;> simp

lemma positioned {x : Fin n → Site N} {b : Site N} {v w : Fin n → Index}
    (a : Aligned i x b v w) (h : r+1 = width n) (u : Fin n → Probe) (U : Field N) :
    sample N (together univ (distribute r v (fun j => carried (w j) (u j)))) U =
      ∏ j, placed (x j + (b+pivot N)) (u j) U := by
  simp only [sample,together,Complex.ofReal_prod,distributed,h,placed]
  simp only [carried,
    Torus.Bridge.Strip.Mask.pull,travel_field]
  refine prod_congr rfl fun j _ => ?_
  have l : locate N (fun d => width n * v j d + w j d) = x j+b :=
    funext fun d => (a j d).1.symm
  rw [l,← add_assoc,add_sub_cancel_right]

end Unpaired

end YMCS.Marked.Shell
end

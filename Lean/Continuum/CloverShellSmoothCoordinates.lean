import CloverShellSmoothPick
import CloverShellOpPack
/-! Coordinates for marks separated in the last direction, with arbitrary transverse offsets. -/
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
variable {w l h : ℕ} {ρ X Y : ℝ}
variable {x : Fin n → ℕ} {y : Fin n → Index} {p : Fin n → Label}

def spots (N : Shape) (x : Fin n → ℕ) (y : Fin n → Index) :=
  fun j => along N (x j) + locate N (y j)

lemma placed_carried (b : Site N) (a : Index) (f : Probe) (U : Field N) :
    placed b (carried a f) U = placed (b+locate N a) f U := by
  have e : slide (locate N a) (slide (b-pivot N) U) =
      slide (b+locate N a-pivot N) U := by
    funext z
    have d : addr (b-pivot N) (addr (locate N a) z.1) =
        addr (b+locate N a-pivot N) z.1 := by
      change z.1 + locate N a + (b-pivot N) = z.1 + (b+locate N a-pivot N)
      abel
    simp only [slide,d]
  simp only [placed,sample,carried,Torus.Bridge.Strip.Mask.pull,travel_field,e]

def tall (x : Fin n → ℕ) (y : Fin n → Index) (p : Fin n → Label) (a : Fin n → Choices β) :=
  line x (fun j => carried (y j) (pick β (p j) (a j)))

lemma sample_tall (N : Shape) (a : Fin n → Choices β) :
    sample N (tall x y p a) = strand p (spots N x y) a := by
  funext U
  simp only [tall,sample_line,placed_carried,spots,strand]
end Unpaired

end YMCS.Marked.Shell
end

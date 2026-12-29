import CloverShellCoarseCentered
/-! The grouped products are exactly the localRead observables with physical scaling. -/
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
variable (S T A E : Arm (id : Mesh 1 → Mesh 1) (approach thermalNode L))
variable {x y : Fin n → Index} {p : Fin n → Label}

def boxProducts (k : ℤ) (q : Mesh 1) (m b : ℕ) (x y : Fin n → Index)
    (p : Fin n → Label) (s : ℕ) :=
  plateAt (beta 1 q.a) k m b x y p s / (q.a:ℂ)^(3*n)

def boxGrid (q : Mesh 1) (x y : Fin n → Index) : Observation 1 n :=
  ⟨rectangle S A E q,inBoxes (dim (S.len q) (A.len q) (E.len q)) x y,0⟩

theorem box_read (k : ℤ) (q : Mesh 1) :
    localRead k p (boxGrid S A E q x y) = boxProducts k q (A.len q) (E.len q) x y p (S.len q) := by
  rw [← array_local,array_raw,avg_div]
  let N := dim (S.len q) (A.len q) (E.len q)
  have e : centerList k (rectangle S A E q) p (inBoxes N x y) =
      fun j => meanAt (beta 1 q.a) k (A.len q) (E.len q) (p j) (S.len q) := by
    funext j
    exact target_const _ _ _ _ 0
  unfold rawArray
  change expectation (beta 1 q.a) k (shifted (beta 1 q.a) p (inBoxes N x y)
    (centerList k (rectangle S A E q) p (inBoxes N x y))) / (q.a:ℂ)^(3*n) = _
  rw [e]
  rfl
end Unpaired

end YMCS.Marked.Shell
end

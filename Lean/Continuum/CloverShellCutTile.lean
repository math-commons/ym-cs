import CloverShellChargeHot
/-! Place a torus clover on the interior outgoing links of one width-eight cell. -/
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

def pivot (N : Shape) : Site N := fun _ => 3

def inner (U : Input) : Tiles 1 :=
  fun a => U (fun t => (a.1.2 t).val,a.2)

lemma inner_cont : Continuous inner := by unfold inner; fun_prop

lemma inner_links (U : Field N) :
    inner (input U) = extractLinks (fun _ : Fin 1 => pivot N) U := by
  funext a
  have h : (fun i => ((a.1.2 i).val : ZMod (N i).val)) =
      atlas (fun _ : Fin 1 => pivot N) a.1 := by
    funext i
    simp only [atlas,offset,centerOffset,pivot,Int.cast_sub,Int.cast_natCast,Int.cast_ofNat]
    abel
  exact congrArg (fun x => U (x,a.2)) h

def inserted (β : ℝ) (p : Label) (U : Input) : ℂ :=
  (β:ℂ) * feature 0 p (inner U)

lemma on_field (w : Wide N) (U : Field N) (β : ℝ) (p : Label) :
    inserted β p (input U) = Y β U (pivot N) p := by
  rw [inserted,inner_links]
  have d := chart (tile_single w (pivot N)) (extractLinks (fun _ : Fin 1 => pivot N) U) U 0 β p
  rw [paste_extract] at d
  exact d.symm

lemma in_cell (t : Axis) {U V : Input} (e : ∀ (x : Index) (j : Axis), x t ≤ 7 →
    (j = t → x t < 7) → U (x,j) = V (x,j)) : inner U = inner V := by
  funext a
  exact e (fun j => (a.1.2 j).val) a.2 (a.1.2 t).isLt.le (fun _ => (a.1.2 t).isLt)

end Unpaired

end YMCS.Marked.Shell
end

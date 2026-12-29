import CloverShellAtlas
import CloverShellPaste
/-! Bounded integer walks give identical links in all embeddings of a tile. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

variable {f h : Field N → ℂ} {L : Period} {t u v : ℝ}
open scoped Classical
variable {S T : Set (Site N)} {D : Field N → ℂ}
variable {B : Fin n → Set (Site N)} {F : Fin n → Field N → ℂ}
variable {δ ρ σ : ℝ} {x y z : Site N} {X : Samples n}
variable {J A : Set (Site N)} {C E : ℝ}
variable {ε : ℝ} {c : Fin n → Site N}
variable {l : Fin n} {b : Fin n → Site M} {w v' : Axis → ℤ}

def small (d : ℤ) (w : Axis → ℤ) := ∀ i, |w i| ≤ d

def encode (w : Axis → ℤ) (h : small 3 w) (i : Axis) : Fin 7 :=
  ⟨(w i + 3).toNat,by have := abs_le.mp (h i); omega⟩

lemma decode (h : small 3 w) : centerOffset (encode w h) = w := by
  funext i
  have := abs_le.mp (h i)
  simp only [centerOffset,encode]
  omega

def inc (w : Axis → ℤ) (i : Axis) := w + Pi.single i 1
def dec (w : Axis → ℤ) (i : Axis) (s : Bool) := if s then w - Pi.single i 1 else w

lemma inc_small {d : ℤ} (a : small d w) (i : Axis) : small (d+1) (inc w i) := by
  intro j
  have e := abs_le.mp (a j)
  rw [abs_le]
  by_cases t : j = i
  · subst j; simp only [inc,Pi.add_apply,Pi.single_eq_same]; omega
  simp only [inc,Pi.add_apply,Pi.single_eq_of_ne t]; omega

lemma dec_small {d : ℤ} (a : small d w) (i : Axis) (s : Bool) : small (d+1) (dec w i s) := by
  intro j
  have e := abs_le.mp (a j)
  rw [abs_le]
  by_cases t : j = i
  · subst j; cases s <;> simp [dec] <;> omega
  cases s <;> simp [dec,Pi.single_eq_of_ne t] <;> omega

lemma inc_eq (x : Site N) (w : Axis → ℤ) (i : Axis) :
    step (offset x w) i = offset x (inc w i) := by
  funext j
  by_cases t : j = i
  · subst j; simp [inc,offset,step,add_assoc]
  simp [inc,offset,step,Pi.single_eq_of_ne t]

lemma dec_eq (x : Site N) (w : Axis → ℤ) (i : Axis) (s : Bool) :
    back (offset x w) i s = offset x (dec w i s) := by
  funext j
  by_cases t : j = i
  · subst j; cases s <;> simp [dec,offset,back,add_sub_assoc]
  cases s <;> simp [dec,offset,back,Pi.single_eq_of_ne t]

abbrev unitTile : Fin 1 → Site (cube 7) := fun _ => 0

lemma unit_fits : Fits unitTile := tile_single (N:=cube 7) (fun _ => le_rfl) 0

def restrictOne (l : Fin n) (W : Tiles n) : Tiles 1 := fun e => W ((l,e.1.2),e.2)

def model (l : Fin n) (W : Tiles n) := paste unitTile (restrictOne l W) 1

lemma align (h : Fits c) (W : Tiles n) (U : Field N)
    (l : Fin n) (a : small 3 w) (i : Axis) :
    paste c W U (offset (c l) w,i) = model l W (offset 0 w,i) := by
  have e := (paste_inside h W U (l,encode w a) i).trans
    (paste_inside unit_fits (restrictOne l W) 1 (0,encode w a) i).symm
  simpa only [atlas,decode,model,unitTile] using e

end YMCS.Marked.Shell
end

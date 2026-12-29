import CloverShellOffsets
/-! Transport both parallel transporters and all four edges of every leaf into the common reference stencil. -/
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

lemma small_up {d e : ℤ} (h : small d w) (q : d ≤ e) : small e w :=
  fun i => (h i).trans q

lemma align_path (h : Fits c) (W : Tiles n) (U : Field N)
    (l : Fin n) (a : small 2 w) (i : Axis) (s : Bool) :
    path (paste c W U) (offset (c l) w) i s = path (model l W) (offset 0 w) i s := by
  simp only [path,dec_eq,align h W U l (dec_small a i s)]

lemma align_face (h : Fits c) (W : Tiles n) (U : Field N)
    (l : Fin n) (a : small 2 w) (i j : Axis) :
    face (paste c W U) (offset (c l) w) i j = face (model l W) (offset 0 w) i j := by
  simp only [face,inc_eq,align h W U l (small_up a (by decide : (2:ℤ) ≤ 3)),
    align h W U l (inc_small a i),align h W U l (inc_small a j)]

lemma align_leaf (h : Fits c) (W : Tiles n) (U : Field N)
    (l : Fin n) (i j : Axis) (s t : Bool) :
    leaf (paste c W U) (c l) i j s t = leaf (model l W) 0 i j s t := by
  have d : small 0 0 := by intro a; simp
  have a := dec_small d j t
  have e := dec_small a i s
  have m := align_path h W U l (small_up d (by decide : (0:ℤ) ≤ 2)) j t
  rw [offset_zero,offset_zero] at m
  unfold leaf
  dsimp only
  rw [m,show back (c l) j t = offset (c l) (dec 0 j t) by
      simpa only [offset_zero] using dec_eq (c l) 0 j t,
    show back (0 : Site (cube 7)) j t = offset 0 (dec 0 j t) by
      simpa only [offset_zero] using dec_eq (0 : Site (cube 7)) 0 j t,
    dec_eq,dec_eq,align_path h W U l (small_up a (by decide : (0:ℤ)+1 ≤ 2)),
    align_face h W U l e]

def feature (l : Fin n) (p : Label) (W : Tiles n) := Y 1 (model l W) 0 p

theorem chart (h : Fits c) (W : Tiles n) (U : Field N)
    (l : Fin n) (β : ℝ) (p : Label) :
    Y β (paste c W U) (c l) p = (β:ℂ) * feature l p W := by
  simp only [feature,Y,clover,align_leaf h W U l,Complex.ofReal_one]
  ring

end YMCS.Marked.Shell
end

import LayerJoin
open Matrix Filter Finset
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator Classical
namespace YMCS.Torus.WilsonFree.Layers
noncomputable section
variable {N : Shape}
variable {S H L E A B C : Kernel N}

variable {P : Kernel N} {m : ℕ}

open Cells
variable {l : ℕ+} {M : Shape} {i j : Axis}

variable {k : Axis} (U : Field (fine l M))

def anchor (l : ℕ+) (a : State M) : State (fine l M) := (start l a.1,a.2)
def lowerState (l : ℕ+) (M : Shape) (a : State (fine l M)) : State M :=
  (parent l M a.1,a.2)

lemma left_start (l : ℕ+) (a : State M) : lowerState l M (anchor l a) = a := by
  simp [lowerState,anchor,parent_start]

lemma anchor_inj (l : ℕ+) (M : Shape) : Function.Injective (anchor (M := M) l) :=
  Function.LeftInverse.injective (left_start l)

def alignedSite (l : ℕ+) (M : Shape) (x : Site (fine l M)) :=
  ∀ i, phase l M i x = 0

lemma at_start (y : Site M) : alignedSite l M (start l y) := by
  intro i
  rw [phase,ZMod.castHom_apply,ZMod.cast_eq_val,start_val,Nat.cast_mul,
    ZMod.natCast_self,zero_mul]

lemma phase_mod (x : Site (fine l M)) (i : Axis) :
    (phase l M i x).val = (x i).val % l.val := by
  rw [phase,ZMod.castHom_apply,ZMod.cast_eq_val,ZMod.val_natCast]

lemma if_aligned {x : Site (fine l M)} (h : alignedSite l M x) :
    start l (parent l M x) = x := by
  funext i
  have p := phase_mod x i
  rw [h,ZMod.val_zero] at p
  have v : (x i).val / l.val < (M i).val := by
    apply (Nat.div_lt_iff_lt_mul (show 0 < l.val from l.property)).mpr
    rw [mul_comm]
    exact ZMod.val_lt _
  have w := Nat.mod_add_div (x i).val l.val
  rw [← p,zero_add] at w
  rw [start,parent,ZMod.val_natCast_of_lt v,w,ZMod.natCast_zmod_val]

lemma hinges_eq (l : ℕ+) (M : Shape) : hinges l M = screen (alignedSite l M) := by
  rw [hinges,layer,layer,layer,keep,keep,keep,screen_times,screen_times]
  apply congrArg screen
  funext x
  apply propext
  refine ⟨fun h i => ?_,fun h => ⟨⟨h 0,h 1⟩,h 2⟩⟩
  fin_cases i
  · exact h.1.1
  · exact h.1.2
  · exact h.2
end
end YMCS.Torus.WilsonFree.Layers

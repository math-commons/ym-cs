import WordExchange

open Finset
open scoped ComplexConjugate
namespace YMCS.Torus.Schur
open YMCS.TreeQuotient YMCS.FourierMinimum YMCS.Torus.Cells
noncomputable section
open scoped Classical
variable {M : Shape} {l : ℕ+}


namespace Estimate
open Prediction

abbrev Residue (l : ℕ+) := Axis → Fin l.val

def residue (l : ℕ+) (M : Shape) (x : Site (fine l M)) : Residue l :=
  fun i => ⟨(x i).val % l.val,Nat.mod_lt _ l.property⟩

def leg (r : Residue l) := ordered (fun i => (r i).val) 0

def crosses (r : Residue l) (i : Axis) := (r i).val + 1 = l.val

def jump (r : Residue l) (i : Axis) : Word Axis :=
  if crosses r i then segment i l.val else []

def advance (r : Residue l) (i : Axis) : Residue l :=
  fun j => if j=i then ⟨((r i).val+1) % l.val,Nat.mod_lt _ l.property⟩ else r j

lemma residue_next (x : Site (fine l M)) (i : Axis) :
    residue l M (x + d _ i) = advance (residue l M x) i := by
  funext j
  by_cases e : j=i
  · subst j
    apply Fin.ext
    simp only [residue,advance,Pi.add_apply,d,Pi.single_eq_same,if_true]
    rw [show x i + 1 = (↑((x i).val + 1) : ZMod (fine l M i).val) by
      rw [Nat.cast_add,Nat.cast_one,ZMod.natCast_zmod_val],ZMod.val_natCast]
    change ((x i).val+1) % (l.val*(M i).val) % l.val = _
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_right _ _),Nat.mod_add_mod]
  · simp [residue,advance,d,e]

lemma count_leg (r : Residue l) (j : Axis) (b : Bool) :
    (leg r).count (j,b) = if b then 0 else (r j).val := by
  fin_cases j <;> cases b <;> simp [leg,ordered,axisWord,List.count_replicate]

theorem path_perm (r : Residue l) (i : Axis) :
    (leg r ++ [(i,false)]).Perm (jump r i ++ leg (advance r i)) := by
  rw [List.perm_iff_count]
  rintro ⟨j,b⟩
  by_cases e : j=i
  · subst j
    have p := (r i).isLt
    by_cases g : crosses r i
    · cases b <;> simp [jump,g,count_leg,TreeQuotient.segment,List.count_replicate,advance]
      rw [show (r i).val+1 = l.val from g,Nat.mod_self,add_zero]
    · have h : (r i).val+1 < l.val := Nat.lt_of_le_of_ne p g
      cases b <;> simp [jump,g,count_leg,advance,Nat.mod_eq_of_lt h]
  · by_cases g : crosses r i <;>
      simp [jump,g,count_leg,TreeQuotient.segment,List.count_replicate,advance,e,Ne.symm e]

lemma source_inj (l : ℕ+) (M : Shape) :
    Function.Injective (start l (M := M)) :=
  Function.LeftInverse.injective (parent_start (l := l) (M := M))

lemma corners (x : Site (fine l M)) (i : Axis) :
    start l (parent l M (x + d _ i)) =
      start l (parent l M x) + offset (d _) (jump (residue l M x) i) := by
  let r := residue l M x
  have h := ((path_perm r i).map (signed (d (fine l M)))).sum_eq
  have a : offset (d _) (leg r) + d (fine l M) i =
      offset (d _) (jump r i) + offset (d _) (leg (advance r i)) := by
    simpa [offset,signed] using h
  have b := endpoint (l := l) (M := M) (x + d _ i)
  change start l (parent l M (x + d _ i)) + offset (d _)
    (leg (residue l M (x + d _ i))) = _ at b
  rw [residue_next] at b
  apply add_right_cancel (b := offset (d (fine l M)) (leg (advance r i)))
  rw [b,add_assoc,← a,← add_assoc,show start l (parent l M x) + offset (d _) (leg r)
    = x from endpoint x]

end Estimate

end
end YMCS.Torus.Schur

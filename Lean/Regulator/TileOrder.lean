import PeriodicTile
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
variable {M : Shape}

namespace Tile
variable {x y : Tile M}

def band (x : Tile M) : ℕ := if i x < j x then 2*(j x).val+1 else 2*(i x).val
def priority (x : Tile M) : ℕ ×ₗ ℕ ×ₗ ℕ :=
  toLex (band x,toLex ((i x).val, (top x (i x)).val))

lemma off_top {k : Axis} (a : i y < k) (b : j y ≠ k) :
    start y k = 0 ∧ base y k = 0 ∧ Torus.step (base y) (j y) k = 0 := by
  have e := (start_other y b).trans (high y a)
  have d := (other (start y) a.ne).trans e
  exact ⟨e,d,(step_other (base y) b).trans d⟩

lemma earlier (a : i x < i y) (b : j x = j y) : priority x < priority y := by
  have e : band x ≤ band y := by
    unfold band
    rw [b]
    have t : (i x).val < (i y).val := a
    have d : (i y).val ≠ (j y).val := fun q => distinct y (Fin.ext q)
    simp only [Fin.lt_def]
    split_ifs <;> omega
  rw [priority,priority,Prod.Lex.toLex_lt_toLex]
  exact e.eq_or_lt.elim (fun g => Or.inr ⟨g,(Prod.Lex.toLex_lt_toLex.mpr (Or.inl a))⟩)
    Or.inl

lemma parallel (w : Wide M) (a : j x = j y)
    (h : start x = base y ∨ start x = start y) :
    x = y ∨ priority x < priority y := by
  rcases lt_trichotomy (i x) (i y) with d|d|d
  · exact Or.inr (earlier d a)
  · rcases h with e|e
    · have b : band x = band y := by rw [band,band,d,a]
      have m : (top x (i x)).val = (down (top y) (i y) (i y)).val := by
        rw [← own,e,d,base_own,coordinate]
      right
      rw [priority,priority,Prod.Lex.toLex_lt_toLex,Prod.Lex.toLex_lt_toLex]
      exact Or.inr ⟨b,Or.inr ⟨congrArg Fin.val d,by rw [m]; exact lower w (top_ne y)⟩⟩
    · exact Or.inl (ext x y (top_eq x y d a e) a)
  · obtain ⟨p,u,_⟩ := off_top d (show j y ≠ i x by rw [← a]; exact (distinct x).symm)
    exfalso
    apply top_ne x
    rw [← own]
    exact h.elim (fun e => e.symm ▸ u) (fun e => e.symm ▸ p)

lemma cross (a : j x = i y)
    (h : start x = base y ∨ start x = Torus.step (base y) (j y)) :
    priority x < priority y := by
  have u : start x (i y) = top y (i y) - 1 := by
    rcases h with h|h
    · rw [h,base_own]
    · rw [h,step_other _ (distinct y).symm,base_own]
  have d : j x < i x := by
    by_contra d
    have b := lt_of_le_of_ne (not_lt.mp d) (distinct x)
    have t : start x (i y) = 0 - 1 := by rw [← a,start,if_pos b,coordinate,high x b]
    exact top_ne y (sub_left_inj.mp (u.symm.trans t))
  have b : i x ≤ j y := by
    by_contra! k
    obtain ⟨_,p,q⟩ := off_top (show i y < i x by rw [← a]; exact d) k.ne
    apply top_ne x
    rw [← own]
    exact h.elim (fun e => e.symm ▸ p) (fun e => e.symm ▸ q)
  have v : band x < band y := by
    rw [band,band,if_neg (not_lt.mpr d.le),if_pos (by rw [← a]; exact d.trans_le b : i y < j y)]
    have t : (i x).val ≤ (j y).val := b
    omega
  rw [priority,priority,Prod.Lex.toLex_lt_toLex]
  exact Or.inl v

end Tile

end
end YMCS.Torus.Vacuum.Forest

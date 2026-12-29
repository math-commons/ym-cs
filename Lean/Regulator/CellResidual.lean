import CellWords

open Finset
open scoped ComplexConjugate
namespace YMCS.Torus.Schur
open YMCS.TreeQuotient YMCS.FourierMinimum YMCS.Torus.Cells
noncomputable section
open scoped Classical
variable {M : Shape} {l : ℕ+}


namespace Estimate
open Prediction

def error (r : Residue l) (i : Axis) : Row :=
  fun M u x =>
    delta (leg r ++ [(i,false)]) (jump r i ++ leg (advance r i)) M u x +
      if crosses r i then line (TreeQuotient.segment i l.val) M u x - mean l i M u x else 0

lemma error_bound (r : Residue l) (i : Axis) : Controlled faceCost (error r i) := by
  have e := exchange (path_perm r i)
  by_cases h : crosses r i
  · exact (e.add (segment_error l i)).change (fun _ _ _ => by simp only [error,if_pos h])
  · exact e.change (fun _ _ _ => by simp only [error,if_neg h,add_zero])

/-- An individual fine link is a sum of translated face terms and
at most one full predicted link. This equality is on the actual tree. -/
theorem split {u : Angle (fine l M)} (hu : (grid l M).slice u)
    (x : Site (fine l M)) (i : Axis) :
    u x i = error (residue l M x) i _ u (start l (parent l M x)) +
      if crosses (residue l M x) i then (grid l M).full u (parent l M x) i else 0 := by
  let r := residue l M x
  let y := start l (parent l M x)
  let z := start l (parent l M (x + d _ i))
  have a : path (d _) u y (leg r) = 0 := hu x
  have b : path (d _) u z (leg (advance r i)) = 0 := by
    have t := hu (x + d _ i)
    change path (d _) u z (leg (residue l M (x + d _ i))) = 0 at t
    rw [residue_next] at t
    exact t
  have ha : path (d _) u y (leg r ++ [(i,false)]) = u x i := by
    rw [concat,a,zero_add,show y + offset (d _) (leg r) = x from endpoint x]
    simp [path,edge]
  have hb : path (d _) u y (jump r i ++ leg (advance r i)) = path (d _) u y (jump r i) := by
    rw [concat,show y + offset (d _) (jump r i) = z from (corners x i).symm,b,add_zero]
  change u x i = error r i _ u y + if crosses r i then mean l i _ u y else 0
  simp only [error,delta,line,ha,hb]
  by_cases h : crosses r i <;> simp [h,jump,path]

theorem link_each {u : Angle (fine l M)} (hu : (grid l M).slice u)
    (x : Site (fine l M)) (i : Axis) :
    Complex.normSq (u x i) ≤
      2 * Complex.normSq (error (residue l M x) i _ u (start l (parent l M x))) +
      2 * Complex.normSq ((grid l M).full u (parent l M x) i) := by
  rw [split hu x i]
  refine (norm_add _ _).trans (add_le_add le_rfl ?_)
  split_ifs
  · exact le_rfl
  · rw [Complex.normSq_zero,mul_zero]
    exact mul_nonneg (by norm_num) (Complex.normSq_nonneg _)

theorem count {α β : Type} [Fintype α] [Fintype β] (f : α → β) (hf : Function.Injective f)
    (g : β → ℝ) (hg : ∀ b, 0 ≤ g b) :
    ∑ x, g (f x) ≤ ∑ y, g y := by
  rw [← sum_image (s := univ) hf.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun b _ _ => hg b)

lemma cell_inj (l : ℕ+) (M : Shape) :
    Function.Injective (fun x => (residue l M x,parent l M x)) := by
  intro x y h
  have a : residue l M x = residue l M y := congrArg Prod.fst h
  have b : parent l M x = parent l M y := congrArg Prod.snd h
  have f (x : Site (fine l M)) :
      start l (parent l M x) + offset (d _) (leg (residue l M x)) = x := endpoint x
  exact (f x).symm.trans (by rw [a,b,f])

theorem at_corners {B : Cost} {f : Row} (h : Controlled B f) (l : ℕ+) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ M (u : Angle (fine l M)),
      ∑ y, Complex.normSq (f _ u (start l y)) ≤ K * B _ u := by
  obtain ⟨K,hK,H⟩ := h
  exact ⟨K,hK,fun M u => (count _ (source_inj l M)
    (fun z => Complex.normSq (f _ u z)) (fun _ => Complex.normSq_nonneg _)).trans (H _ _)⟩

end Estimate

end
end YMCS.Torus.Schur

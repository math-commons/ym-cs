import TreeIndices
open Matrix Filter Finset
open scoped Topology ComplexConjugate
namespace YMCS.Torus.Vacuum
open Prediction
noncomputable section
variable {M : Shape} {l : ℕ+}


open MeasureTheory
open scoped Classical
namespace Slice
open Cells Schur.Estimate LatticePaths

def marked (l : ℕ+) (M : Shape) (e : Edge l M) := ∃ x : Node l M, incoming x = e
abbrev Fixed (l : ℕ+) (M : Shape) := {e // marked l M e}
abbrev Free (l : ℕ+) (M : Shape) := {e // ¬ marked l M e}

def roots (l : ℕ+) (M : Shape) : Site M ≃ {x // Root l M x} where
  toFun y := ⟨start l y,root_at y⟩
  invFun x := parent l M x.val
  left_inv := parent_start
  right_inv x := Subtype.ext (corner_of_root x.property)

theorem fixed_count (l : ℕ+) (M : Shape) :
    Fintype.card (Fixed l M) = Fintype.card (Site (fine l M)) - Fintype.card (Site M) := by
  let e : Node l M ≃ Fixed l M := Equiv.ofInjective _ incoming_inj
  rw [← Fintype.card_congr e]
  unfold Node
  rw [Fintype.card_subtype_compl,← Fintype.card_congr (roots l M)]

theorem free_count (l : ℕ+) (M : Shape) :
    Fintype.card (Free l M) = 2 * Fintype.card (Site (fine l M)) + Fintype.card (Site M) := by
  unfold Free
  rw [Fintype.card_subtype_compl,
    show Fintype.card {e // marked l M e} = _ from fixed_count l M]
  unfold Edge
  rw [Fintype.card_prod,
    show Fintype.card Axis = 3 by simp [Axis]]
  have h := Fintype.card_le_of_injective _ (source_inj l M)
  omega

lemma frame_root (U : Field (fine l M)) {x : Site (fine l M)} (h : Root l M x) :
    frame l M U x = 1 := by rw [frame,empty_of_root h,Links.along]

lemma frame_next (U : Field (fine l M)) (x : Node l M) :
    frame l M U x.val = frame l M U (prev x) * U (incoming x) := by
  have e : (links U).endAt (start l (parent l M (prev x))) (tree l M (prev x)) = prev x :=
    endpoint _
  rw [frame,tree_last,← same_cell x,Links.join,e,Links.along,Links.along,mul_one]
  rfl

lemma depth {P : Site (fine l M) → Prop}
    (hz : ∀ x, Root l M x → P x) (hs : ∀ x : Node l M, P (prev x) → P x.val) :
    ∀ x, P x := by
  have aux (n : ℕ) : ∀ x, (tree l M x).length < n → P x := by
    induction n with
    | zero => intro x h; omega
    | succ n ih =>
      intro x hx
      by_cases h : Root l M x
      · exact hz x h
      · let z : Node l M := ⟨x,h⟩
        refine hs z (ih _ ?_)
        change (tree l M z.val).length < _ at hx
        rw [tree_last,List.length_append] at hx
        simpa using hx
  exact fun x => aux _ x (lt_add_one _)

lemma frame_depends {U V : Field (fine l M)} (h : ∀ e : Fixed l M, U e = V e) :
    frame l M U = frame l M V := by
  funext x
  apply depth (P := fun y => frame l M U y = frame l M V y) _ _ x
  · exact fun _ hy => (frame_root _ hy).trans (frame_root _ hy).symm
  · intro y ih
    rw [frame_next,frame_next,ih,h ⟨incoming y,y,rfl⟩]

theorem tree_iff {U : Field (fine l M)} :
    OnTree l M U ↔ ∀ e : Fixed l M, U e = 1 := by
  constructor
  · intro h e
    obtain ⟨e,y,rfl⟩ := e
    have a := frame_next U y
    rw [h _,h _,one_mul] at a
    exact a.symm
  · intro h
    apply depth (P := fun x => frame l M U x = 1) (fun _ hx => frame_root _ hx)
    intro y ih
    rw [frame_next,ih,one_mul]
    exact h ⟨incoming y,y,rfl⟩

end Slice

end
end YMCS.Torus.Vacuum

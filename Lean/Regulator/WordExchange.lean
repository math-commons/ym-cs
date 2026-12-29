import PathEstimate

open Finset
open scoped ComplexConjugate
namespace YMCS.Torus.Schur
open YMCS.TreeQuotient YMCS.FourierMinimum YMCS.Torus.Cells
noncomputable section
open scoped Classical
variable {M : Shape} {l : ℕ+}


namespace Estimate
open Prediction

def delta (p q : Word Axis) : Row := fun M u x => line p M u x - line q M u x

lemma swap (a b : Axis × Bool) (p : Word Axis) :
    Controlled faceCost (delta (a :: b :: p) (b :: a :: p)) := by
  rcases a with ⟨i,s⟩
  rcases b with ⟨j,t⟩
  cases s <;> cases t
  · apply (face i j).change
    intro M u x
    simp [delta,line,path,signed,edge,curl,add_right_comm x (d M i) (d M j)]
    ring
  · apply ((face j i).shift (fun M => -d M j)).change
    intro M u x
    simp [delta,line,path,signed,edge,curl,sub_eq_add_neg,add_right_comm x (d M i) (-d M j)]
    ring
  · apply ((face j i).shift (fun M => -d M i)).change
    intro M u x
    simp [delta,line,path,signed,edge,curl,sub_eq_add_neg,add_right_comm x (d M j) (-d M i)]
    ring
  · apply ((face i j).shift (fun M => -d M i + -d M j)).change
    intro M u x
    simp [delta,line,path,signed,edge,curl,sub_eq_add_neg,
      ← add_assoc,add_right_comm x (-d M j) (-d M i),
      add_right_comm (x + -d M i) (-d M j) (d M i)]
    ring

theorem exchange {p q : Word Axis} (h : p.Perm q) : Controlled faceCost (delta p q) := by
  induction h with
  | nil => exact (Controlled.zero _).change fun _ _ _ => sub_self _
  | cons a _ ih =>
    exact (ih.shift (fun M => signed (d M) a)).change fun M u x => by
      simp [delta,line,path]
  | swap => exact swap _ _ _
  | trans _ _ hp hq =>
    exact (hp.add hq).change fun M u x => by unfold delta; ring

def staple (l : ℕ+) (i : Axis) (a : Seeds l) :=
  walks l a ++ (segment i l.val ++ rev (walks l a))

theorem detour (l : ℕ+) (i : Axis) (a : Seeds l) :
    Controlled faceCost (delta (segment i l.val) (staple l i a)) := by
  let p := walks l a
  let q := segment i l.val
  apply (exchange (p := q ++ p) (q := p ++ q) List.perm_append_comm).change
  intro M u x
  change path (d M) u x q - path (d M) u x (p ++ (q ++ rev p)) =
    path (d M) u x (q++p) - path (d M) u x (p++q)
  rw [concat,concat,concat,concat,add_right_comm x (offset _ p),
    (back _ _ _ _).1]
  ring

def weight (l : ℕ+) (_ : Seeds l) : ℂ := (Fintype.card (Seeds l):ℂ)⁻¹

def mean (l : ℕ+) (i : Axis) : Row :=
  fun M u x => ∑ a, weight l a * line (staple l i a) M u x

theorem mean_link (l : ℕ+) (i : Axis) : Controlled linkCost (mean l i) :=
  Controlled.sum _ (fun a => (line_bound (staple l i a)).scale (weight l a))

theorem segment_error (l : ℕ+) (i : Axis) :
    Controlled faceCost (fun M u x => line (segment i l.val) M u x - mean l i M u x) := by
  apply (Controlled.sum (fun a M u x => weight l a * delta (segment i l.val)
    (staple l i a) M u x) (fun a => (detour l i a).scale (weight l a))).change
  intro M u x
  have e : ∑ a, weight l a = 1 := (grid l M).sum
  simp only [delta,mul_sub,sum_sub_distrib,← sum_mul,e,one_mul,mean]

end Estimate

end
end YMCS.Torus.Schur

import SignedTent
open Matrix Filter Finset
open scoped Matrix.Norms.L2Operator Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice Comparison YMCS.LatticePaths
noncomputable section
variable {M : Shape} {K R : ℕ} {U V : Field M} {δ r ε : ℝ}
namespace Fold

lemma stable {x y : Site M} {i j : Axis} (K : ℕ) (b : i ≠ j) :
    (dirs x K (step y i)).1 j = (dirs x K y).1 j ∧
    (dirs x K (step y i)).2 j = (dirs x K y).2 j := by
  simp [dirs,step_other _ b]

lemma rise {x y : Site M} {i : Axis}
    (h : front K (y i-x i+1).val = front K (y i-x i).val+1)
    (m : back K (M i).val (y i-x i+1).val = back K (M i).val (y i-x i).val) :
    dirs x K (step y i) = more (dirs x K y) i false := by
  apply Prod.ext <;> funext j <;> by_cases b : i = j
  · subst j; simpa only [dirs,more,Bool.false_eq_true,if_false,plus,Pi.add_apply,
      Pi.single_eq_same,coord] using h
  · simp [dirs,more,plus,step_other _ b,Pi.single_eq_of_ne (Ne.symm b)]
  · subst j; simpa only [dirs,more,Bool.false_eq_true,if_false,coord] using m
  · simp [dirs,more,step_other _ b]

lemma fall {x y : Site M} {i : Axis}
    (h : front K (y i-x i+1).val = front K (y i-x i).val)
    (m : back K (M i).val (y i-x i).val = back K (M i).val (y i-x i+1).val+1) :
    dirs x K y = more (dirs x K (step y i)) i true := by
  apply Prod.ext <;> funext j <;> by_cases b : i = j
  · subst j; simpa only [dirs,more,if_true,coord] using h.symm
  · simp [dirs,more,step_other _ b]
  · subst j; simpa only [dirs,more,if_true,plus,Pi.add_apply,Pi.single_eq_same,coord] using m
  · simp [dirs,more,plus,step_other _ b,Pi.single_eq_of_ne (Ne.symm b)]

theorem next (x y : Site M) (i : Axis) (w : roomier M K) :
    dirs x K (step y i) = dirs x K y ∨
    (∃ b, dirs x K (step y i) = more (dirs x K y) i b) ∨
    (∃ b, dirs x K y = more (dirs x K (step y i)) i b) := by
  rcases change (y i-x i) (w i) with ⟨h,m⟩|⟨h,m⟩|⟨h,m⟩|⟨h,m⟩|⟨h,m⟩
  · left
    apply Prod.ext <;> funext j <;> by_cases b : i = j
    · subst j; simp only [dirs,coord,h]
    · exact (stable K b).1
    · subst j; simp only [dirs,coord,m]
    · exact (stable K b).2
  · exact Or.inr (Or.inl ⟨false,rise h m⟩)
  · refine Or.inr (Or.inr ⟨false,?_⟩)
    apply Prod.ext <;> funext j <;> by_cases b : i = j
    · subst j; simp only [dirs,more,Bool.false_eq_true,if_false,plus,Pi.add_apply,
        Pi.single_eq_same,coord,h]
    · simp [dirs,more,plus,step_other _ b,Pi.single_eq_of_ne (Ne.symm b)]
    · subst j; simp only [dirs,more,Bool.false_eq_true,if_false,coord,m]
    · simp [dirs,more,step_other _ b]
  · refine Or.inr (Or.inl ⟨true,?_⟩)
    apply Prod.ext <;> funext j <;> by_cases b : i = j
    · subst j; simp only [dirs,more,if_true,coord,h]
    · simp [dirs,more,step_other _ b]
    · subst j; simp only [dirs,more,if_true,plus,Pi.add_apply,Pi.single_eq_same,coord,m]
    · simp [dirs,more,plus,step_other _ b,Pi.single_eq_of_ne (Ne.symm b)]
  · exact Or.inr (Or.inr ⟨true,fall h m⟩)
end Fold

end
end YMCS.Torus.Vacuum.Forest

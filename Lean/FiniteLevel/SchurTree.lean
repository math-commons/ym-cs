import SchurRealLinks
/-!
# Every real source has a tree representative of identical Schur pairing
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Block

open scoped RealInnerProductSpace

open YMCS.Torus YMCS.Torus.Cells
open YMCS.TreeQuotient
variable {M : Shape} {l : ℕ+} {β τ : ℝ}

lemma path_add (A B : Angle M) (D : Axis → Site M) (x : Site M) (w : Word Axis) :
    YMCS.TreeQuotient.path D (A+B) x w = YMCS.TreeQuotient.path D A x w + YMCS.TreeQuotient.path D B x w := by
  induction w generalizing x with
  | nil => simp [YMCS.TreeQuotient.path]
  | cons a w ih =>
    rcases a with ⟨i,b⟩
    cases b <;> simp [YMCS.TreeQuotient.path,edge,ih] <;> ring

lemma path_neg (A : Angle M) (D : Axis → Site M) (x : Site M) (w : Word Axis) :
    YMCS.TreeQuotient.path D (-A) x w = -YMCS.TreeQuotient.path D A x w := by
  induction w generalizing x with
  | nil => simp [YMCS.TreeQuotient.path]
  | cons a w ih =>
    rcases a with ⟨i,b⟩
    cases b <;> simp [YMCS.TreeQuotient.path,edge,ih] <;> ring

def tree (l : ℕ+) (M : Shape) : AddSubgroup (Fields (fine l M)) where
  carrier := {A | ∀ i, (grid l M).slice (angle A i)}
  zero_mem' := by
    intro i x
    rw [angle_zero]
    have h := path_add (M:=fine l M) 0 0 (grid l M).d ((grid l M).corner ((grid l M).cell x))
      ((grid l M).tree x)
    rw [zero_add] at h
    exact (add_eq_left.mp h.symm)
  add_mem' := by
    intro a b ha hb i x
    rw [angle_add,path_add,ha i x,hb i x,add_zero]
  neg_mem' := by
    intro a ha i x
    have h : angle (-a) i = -angle a i := by funext y j; simp [angle]
    rw [h,path_neg,ha i x,neg_zero]

lemma real_curl (u : Angle M) (D : Axis → Site M) (x : Site M) (i j : Axis) :
    curl D (Schur.re u) x i j = ((curl D u x i j).re : ℂ) := by
  simp [curl,Schur.re]

theorem tree_meets {C : Schur.Cov (fine l M)} (p : Schur.Positive C)
    (x : Fields (fine l M)) :
    ∃ b ∈ tree l M, Same (metric β C) b x := by
  choose u hu using fun i => (grid l M).fit (angle x i) 0
  let b : Fields (fine l M) := fun i z a => (u i z a).re
  have e (i) : angle b i = Schur.re (u i) := rfl
  refine ⟨b, ?_, metric_same p ?_⟩
  · intro i
    rw [e]
    exact Schur.slice_re (hu i).1
  intro i
  funext z a c
  change curl (grid l M).d (angle b i) z a c = curl (grid l M).d (angle x i) z a c
  rw [e,real_curl,(hu i).2.1,← real_curl,show Schur.re (angle x i) = _ from angle_real x i]

#print axioms path_add
#print axioms path_neg
#print axioms real_curl
#print axioms tree_meets

end YMCS.Curvature.Block

import FusionColors
/-!
# Only one matching survives when the centers separate
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.MixedUV
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox FiveBox
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong
open InfiniteBox.FiniteRead.Fusion.Strong.Eight
open XJ.Match.Cross.Gram.Board (Vertex)
variable {I : Type} [Fintype I]
variable {l r n : ℕ} {c : Free.Span} {d u v : ℝ}

omit [Fintype I] in
lemma flip_flip (x : Leg I) : flip (flip x) = x := (direct I).property.1 x

lemma bad_leg {σ : Matching I} (d : σ ≠ direct I) :
    ∃ x, before x (σ.val x) ∧ σ.val x ≠ flip x := by
  by_contra! h
  apply d
  apply Subtype.ext
  funext x
  change σ.val x = flip x
  by_cases i : before x (σ.val x)
  · exact h _ i
  have e : before (σ.val x) x := (order_leg (no_fixed _ _)).mpr i
  have k := σ.property.1 x
  have b := h (σ.val x) (by rwa [k])
  rw [k] at b
  exact (flip_flip (σ.val x)).symm.trans (congrArg flip b.symm)

theorem off_weight {σ : Matching I} (d : σ ≠ direct I) (z : ℂ) :
    weight (within I z) σ = 0 := by
  obtain ⟨x,b,c⟩ := bad_leg d
  unfold weight
  rw [prod_eq_zero (mem_univ x) (by rw [if_pos b,within,if_neg c]),mul_zero]

theorem wick_value (I : Type) [Fintype I] (z : ℂ) :
    wick (within I z) = (3*z^2)^Fintype.card I := by
  rw [wick,sum_eq_single (direct I)]
  · exact direct_weight I z
  · exact fun _ _ d => off_weight d z
  · simp

#print axioms flip_flip
#print axioms bad_leg
#print axioms off_weight
#print axioms wick_value

end YMCS.Marked.FiniteLevel.MixedUV

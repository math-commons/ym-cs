import SchurFeature
/-!
# Constructing a terminal Gaussian on the real image of the Schur currents
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Block

open scoped RealInnerProductSpace

open YMCS.Torus YMCS.Torus.Cells YMCS.FourierMinimum
variable {M : Shape} {β : ℝ} {C : Schur.Cov M}

abbrev Terminal (β : ℝ) (C : Schur.Cov M) := LinearMap.range (feature β C)

private lemma choose_terminal (β : ℝ) (C : Schur.Cov M) :
    ∃ B : Terminal β C →L[ℝ] Fields M,
      ∀ z, feature β C (B z) = z.val := by
  obtain ⟨b,h⟩ := (feature β C).rangeRestrict.exists_rightInverse_of_surjective
    (feature β C).range_rangeRestrict
  refine ⟨LinearMap.toContinuousLinearMap b, ?_⟩
  intro z
  exact congrArg Subtype.val (DFunLike.congr_fun h z)

def terminal (β : ℝ) (C : Schur.Cov M) : Terminal β C →L[ℝ] Fields M :=
  (choose_terminal β C).choose

lemma terminal_feature (z : Terminal β C) : feature β C (terminal β C z) = z.val :=
  (choose_terminal β C).choose_spec z

theorem terminal_iso (p : Schur.Positive C) (z w : Terminal β C) :
    metric β C (terminal β C z) (terminal β C w) = ⟪z,w⟫ := by
  rw [← feature_metric p, terminal_feature, terminal_feature]
  rfl

theorem terminal_ladder (p : Schur.Positive C) :
    Ladder (metric β C) (terminal β C) := by
  refine Ladder.stop ?_ (terminal_iso p)
  intro x
  refine ⟨(feature β C).rangeRestrict x, ?_⟩
  intro y
  rw [← feature_metric p, ← feature_metric p, terminal_feature]
  rfl

theorem end_solved (h : Schur.History M β C) :
    Ladder (metric β C) (terminal β C) := terminal_ladder (Schur.history h).2.1

#print axioms choose_terminal
#print axioms terminal_feature
#print axioms terminal_iso
#print axioms terminal_ladder
#print axioms end_solved

end YMCS.Curvature.Block

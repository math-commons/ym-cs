import GibbsDensity
import DualDeletion
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.TwoFields
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape} {J : Type}

open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.Degrees YMCS.RootCount
open MeasureTheory YMCS.Vertices YMCS.PatchLaw YMCS.Occurrence
variable {m H C : ℝ} (s : Scale l m H) (q : J → Point (fine l M) 1)
variable (G : Source l M J) {P : Parameters}


lemma coordinateBounds : Gibbs.Coordinates (input s q G) := by
  constructor
  · intro a j x y
    rw [dist_eq_norm,← Real.norm_eq_abs]
    exact PiLp.norm_apply_le (x-y) (slotOf (high a.val.2) j).2
  intro a j x y
  change Gibbs.mid y x (slotOf (high a.val.2) j).2 = (_ + _) / 2
  rw [Gibbs.mid,PiLp.smul_apply,PiLp.add_apply,smul_eq_mul]
  simp only [input]
  ring

variable [LinearOrder (Free l M)] {L : Type} {n : ℝ}
    (A : Conditioning.Cover (Free l M) L n)

theorem local_input (b : Anchors s q C G) (a : Tuning s C P)
    (u : J → ℂ) (hu : ∀ i, ‖u i‖ ≤ 1)
    (distances : ∀ i j, A.d i j = dist (anchor l M i) (anchor l M j)) :
    Gibbs.Local (input s q G) P (factors s q u) A (rateOut s) := by
  have h := JointMasks.plain (rate_pos s).le (nonneg q) (allowance s q)
  refine ⟨joint_row s q G b a,JointMasks.decorate_bound external h u hu,?_⟩
  intro d i hi j hj
  have r := fits q d _ (keeps_high q d i hi) _ (keeps_high q d j hj)
  have w : ‖factors s q u d‖ ≤ ‖rebate s q d‖ :=
    (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _)
      ((character u hu).le (external d)))
  rw [distances,mul_comm]
  exact (mul_le_mul w (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left r
    (rate_pos s).le)) (Real.exp_pos _).le (norm_nonneg _)).trans (allowance s q d)

lemma controlled_dec {I X : Type} [Fintype I] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {d e : DecidableEq I} {B : Conditioning.Cover I L n} {b r : ℝ}
    {f : (I → X) → ℝ} {K : I → I → ℝ}
    (p : @Gibbs.Controlled I L _ d X _ _ _ B b r f K) :
    @Gibbs.Controlled I L _ e X _ _ _ B b r f K := by
  rwa [Subsingleton.elim e d]

/-- Exact local estimates for the joint high expansion at any output
source in its polydisk. No assumption on a conditional law is left. -/
theorem conditioned (b : Anchors s q C G) (a : Tuning s C P)
    (u : J → ℂ) (hu : ∀ i, ‖u i‖ ≤ 1)
    (distances : ∀ i j, A.d i j = dist (anchor l M i) (anchor l M j)) :
    Gibbs.Controlled A (rateOut s) (P.δ/P.t)
      (Gibbs.exponent (input s q G) P (factors s q u))
      (Gibbs.matrix (input s q G) P (factors s q u)) :=
  controlled_dec ((local_input s q G A b a u hu distances).controlled (rate_pos s).le (coordinateBounds s q G))

lemma tight_dec {I X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {d e : DecidableEq I} {r : ℝ} {f : (I → X) → ℝ}
    (p : @Gibbs.Tight I X d _ _ r f) :
    @Gibbs.Tight I X e _ _ r f := by
  rwa [Subsingleton.elim e d]

theorem tighter (b : Anchors s q C G) (a : Tuning s C P)
    (u : J → ℂ) (hu : ∀ i, ‖u i‖ ≤ 1)
    (distances : ∀ i j, A.d i j = dist (anchor l M i) (anchor l M j)) :
    ∀ z, 1 ≤ z → z ≤ P.δ/P.t →
      Gibbs.Tight z (Gibbs.exponent (input s q G) P (factors s q u)) :=
  fun _ g h => tight_dec ((local_input s q G A b a u hu distances).tighter
    (rate_pos s).le (coordinateBounds s q G) g h)

end
end YMCS.Torus.Vacuum.Slice.TwoFields

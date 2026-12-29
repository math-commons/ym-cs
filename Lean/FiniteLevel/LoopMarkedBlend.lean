import LoopMarkedDoubleRow
import LoopMarkedCrossMove

/-!
# Multipliers attached to anchored families on the actual clipped box
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.WilsonLoop.Marked
open YMCS.Vertices YMCS.CountableRows YMCS.Torus.Vacuum
open YMCS.Marked.Rows

open Cells Slice YMCS.Ward.Path
open YMCS.AbsoluteSeries YMCS.SpatialCost
open Slice.BoundMarks (Live Letter)
variable {n : ℕ} {l : ℕ+} {M : Shape} {J : Type} {m H : ℝ}
    (s : Scale l m H) (P : Parameters)
    (p : J → Point (fine l M) 1)
    (A : Fin n → AbsoluteSeries.A (TwoFields.Key l M J))
    (q : Fin n → Site (fine l M)) (σ : ℝ)



def blend {K : Type} [SMul ℝ K] (R : Fin n → Prop) (k u : ℝ) (F : Fin n → K) :=
  fun i => (if R i then u else k) • F i

lemma read_blend [LinearOrder (Free l M)] (hσ : 0 ≤ σ) (w : Row (letter s p A q σ) P)
    (R : Fin n → Prop) (k u : ℝ) (x : J → ℂ) (hx : ∀ j, ‖x j‖ ≤ 1)
    (X : Modes l M) (h : X ∈ Gibbs.box (Free l M) (P.δ/P.t)) :
    source (letter s p A q σ) P
        (fork (fun a => R a.1) k u ((costed s p A q σ).eval x)) X =
      all_values s (blend R k u A) P.t x X := by
  have t := source_sum (letter s p A q σ) P _ w
    ((costed s p A q σ).bound hσ x hx) X
  let c := fun a : Letter l M J n => ((if R a.1 then u else k):ℂ)
  have b (a) : ‖c a‖ ≤ max |k| |u| := by
    unfold c
    split <;> rw [Complex.norm_real,Real.norm_eq_abs]
    exact le_max_right _ _
    exact le_max_left _ _
  have g : Summable (fun a => fork (fun a => R a.1) k u ((costed s p A q σ).eval x) a *
      (letter s p A q σ).term P X a) := by
    refine Summable.of_norm_bounded (t.norm.mul_left (max |k| |u|)) ?_
    intro i
    rw [fork,mul_assoc,norm_mul]
    exact mul_le_mul_of_nonneg_right (b i) (norm_nonneg _)
  unfold source all_values
  rw [g.tsum_prod,tsum_fintype]
  apply sum_congr rfl
  intro i _
  rw [blend,read_scale,BoundMarks.value,← tsum_mul_left]
  apply tsum_congr
  intro a
  rw [fork,mul_assoc,letter_term,BoundMarks.term _ _ _ _ _ X h]
  by_cases hi : R i <;> simp only [hi,if_true,if_false] <;> rfl

variable {ι γ : Type} [LinearOrder ι] (U : Input ι γ Colour.Triple ℂ)

lemma target_row (a : Target U P) : Row U P := by
  intro F x
  refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (show 8*((U.S i).card:ℝ) ≤ 8*((U.S i).card+1:ℝ) by linarith))
    (U.charge_nn P i)).trans ((a _).trans ?_)
  linarith [P.hc]

#print axioms read_blend
#print axioms target_row
end YMCS.Torus.WilsonLoop.Marked

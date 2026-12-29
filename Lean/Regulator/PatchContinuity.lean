import ChartVariation
open Matrix Filter Finset
open scoped Topology ComplexConjugate
namespace YMCS.Torus.Vacuum
open Prediction
noncomputable section
variable {M : Shape} {l : ℕ+}

open LatticePaths

lemma along_continuous (x : Site M) (w : List Dir) :
    Continuous (fun U : Field M => (links U).along x w) := by
  induction w generalizing x with
  | nil => exact continuous_const
  | cons a w ih =>
    have h : Continuous (fun U : Field M => (links U).U x a) := by
      simp only [links]
      split_ifs <;> fun_prop
    exact h.mul (ih (x + (links (1:Field M)).shift a))

lemma along_identity (x : Site M) (w : List Dir) :
    (links (1:Field M)).along x w = 1 := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih => rw [Links.along,ih]; simp [links]

theorem tree_closed (l : ℕ+) (M : Shape) :
    IsClosed {x : Space (Cells.fine l M) | OnTree l M (lift x)} := by
  unfold OnTree
  rw [Set.setOf_forall]
  exact isClosed_iInter fun y => isClosed_eq ((along_continuous (Cells.start l
    (Cells.parent l M y)) (Cells.tree l M y)).comp cont_lift) continuous_const

theorem tree_one (l : ℕ+) (M : Shape) : OnTree l M 1 :=
  fun _ => along_identity _ _

/-- The normalization is continuous only on the regular piece of its
definition. This lemma makes no assertion across the fallback surface. -/
lemma prediction_near {J : Type} [Fintype J] (x : Site M) (w : J → ℂ)
    (hs : ∑ j, w j = 1) (p : J → List Dir) (b : List Dir) :
    ∀ᶠ U in 𝓝 (1:Field M), ContinuousAt (fun F => prediction F x w p b) U := by
  let A (U : Field M) := avg w (fun j => ((links U).along x (p j)).val)
  have ha : Continuous A := by
    refine continuous_matrix (fun i j => ?_)
    exact continuous_finsetSum _ (fun r _ => continuous_const.mul
      ((along_continuous x (p r)).subtype_val.matrix_elem i j))
  have ho : A 1 = 1 := by
    ext i j
    simp only [A,avg,of_apply,along_identity,show (1:SU).val = (1:Block) from rfl,
      ← sum_mul,hs,one_mul]
  have h : Continuous (fun U => Prediction.size (A U)) := cont_size.comp ha
  have ha0 : (1:ℝ)/2 < Prediction.size (A 1) := by norm_num [ho,Prediction.size]
  filter_upwards [(h.tendsto 1).eventually (lt_mem_nhds ha0)] with U hU
  have hU' : 1/2 < Prediction.size (A U) := hU
  have hp : Prediction.size (A U) ≠ 0 := by linarith
  have hm := ((Complex.continuous_ofReal.comp h).continuousAt.inv₀
    (Complex.ofReal_ne_zero.mpr hp)).smul (ha.continuousAt (x := U))
  refine hm.congr ?_
  filter_upwards [(h.tendsto U).eventually (lt_mem_nhds hU')] with F hF
  change _ = Prediction.choose (A F) _
  rw [Prediction.choose,if_pos (le_of_lt hF)]
  rfl

theorem predict_near (l : ℕ+) (M : Shape) :
    ∀ᶠ U in 𝓝 (1:Field (Cells.fine l M)), ContinuousAt (predict l M) U := by
  simp only [ContinuousAt,tendsto_pi_nhds,eventually_all]
  rintro ⟨y,a⟩
  simp only [tendsto_subtype_rng]
  exact prediction_near (Cells.start l y) (Cells.grid l M).w (Cells.grid l M).sum
    (fun r => Cells.walks l r ++ (TreeQuotient.segment a l.val ++
      TreeQuotient.rev (Cells.walks l r))) (TreeQuotient.segment a l.val)

lemma defect_continuous : Continuous defect :=
  continuous_const.sub ((Complex.continuous_re.comp
    (continuous_subtype_val.matrix_trace)).div_const _)

theorem charge_near (β τ : ℝ) {A : Field (Cells.fine l M) → ℝ} (h : Continuous A) :
    ∀ᶠ x in 𝓝 (0 : Space (Cells.fine l M)), ∀ V,
      ContinuousAt (Function.uncurry (fun Y z => charge l M β τ A Y (lift z))) (V,x) := by
  have ht : Tendsto lift (𝓝 (0:Space (Cells.fine l M))) (𝓝 1) := by
    simpa only [lift_zero] using (cont_lift.tendsto (0:Space (Cells.fine l M)))
  filter_upwards [ht.eventually (predict_near l M)] with x hx V
  let X := Field M × Space (Cells.fine l M)
  have g : Continuous (fun z : X => lift z.2) := cont_lift.comp continuous_snd
  have k : ContinuousAt (fun z : X => predict l M (lift z.2)) (V,x) :=
    hx.tendsto.comp (g.tendsto (V,x))
  refine ((h.comp g).continuousAt).add (continuousAt_const.mul ?_)
  refine tendsto_finsetSum univ (fun i _ => tendsto_finsetSum univ (fun y _ => ?_))
  have e : ContinuousAt (fun z : X => z.1 (y,i)) (V,x) :=
    ((continuous_apply _).comp continuous_fst).continuousAt
  exact defect_continuous.continuousAt.comp (e.mul
    (((continuous_apply (y,i)).continuousAt.comp k).inv))

end
end YMCS.Torus.Vacuum

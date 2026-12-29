import RegularPaths
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape} {β τ : ℝ}
    {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
variable {r b t σ q d : ℝ}

lemma good_prediction {J : Type} [Fintype J] (x : Site M) (w : J → ℂ)
    (p : J → List Dir) (b : List Dir) {U : Field M}
    (hU' : 1/2 < Prediction.size (avg w (fun j => ((links U).along x (p j)).val))) :
    ContinuousAt (fun F => prediction F x w p b) U := by
  let A (U : Field M) := avg w (fun j => ((links U).along x (p j)).val)
  have ha : Continuous A := by
    refine continuous_matrix (fun i j => ?_)
    exact continuous_finsetSum _ (fun r _ => continuous_const.mul
      ((along_continuous x (p r)).subtype_val.matrix_elem i j))
  have h : Continuous (fun U => Prediction.size (A U)) := cont_size.comp ha
  have hp : Prediction.size (A U) ≠ 0 := by linarith
  have hm := ((Complex.continuous_ofReal.comp h).continuousAt.inv₀
    (Complex.ofReal_ne_zero.mpr hp)).smul (ha.continuousAt (x := U))
  refine hm.congr ?_
  filter_upwards [(h.tendsto U).eventually (lt_mem_nhds hU')] with F hF
  change _ = Prediction.choose (A F) _
  rw [Prediction.choose,if_pos (le_of_lt hF)]
  rfl

def safePrediction (l : ℕ+) (q : ℝ) :=
  ∀ {N : Shape} {U : Field (fine l N)}, Small q U → ContinuousAt (Vacuum.predict l N) U

theorem safe_window (l : ℕ+) : ∃ q, 0 < q ∧ safePrediction l q := by
  let N₀ : Shape := fun _ => 1
  let p (a : Axis) := fun i => walks l i ++ (TreeQuotient.segment a l.val ++
    TreeQuotient.rev (walks l i))
  have f := fun a => good_mean (grid l N₀).w (grid l N₀).sum (p a)
  choose z u d using f
  refine ⟨univ.inf' univ_nonempty z,by simp [u],?_⟩
  intro N U s
  simp only [ContinuousAt,tendsto_pi_nhds]
  rintro ⟨y,a⟩
  simp only [tendsto_subtype_rng]
  exact good_prediction (Cells.start l y) (grid l N).w (p a) (TreeQuotient.segment a l.val)
    (d a (small_mono s (inf'_le z (mem_univ a))) _)

theorem output_cont (B : Branch l M β τ A) (h : Continuous A) (c : Continuous B.center)
    (g : safePrediction l q) (fit : ∀ V, Small q (B.center V)) :
    Continuous B.output := by
  apply continuous_iff_continuousAt.mpr
  intro V
  have k : ContinuousAt (fun z => Vacuum.predict l M (B.center z)) V :=
    (g (fit V)).comp c.continuousAt
  refine (h.comp c).continuousAt.add (continuousAt_const.mul ?_)
  refine tendsto_finsetSum univ (fun i _ => tendsto_finsetSum univ (fun y _ => ?_))
  exact defect_continuous.continuousAt.comp ((continuous_apply (y,i)).continuousAt.mul
    (((continuous_apply (y,i)).continuousAt.comp k).inv))

end
end YMCS.Torus.Vacuum.Slice.Continuation

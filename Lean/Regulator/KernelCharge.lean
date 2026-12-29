import PhysicalEntries
import PhaseGerm
import LongWhitening
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape} {β τ : ℝ}
    {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
variable {r b t σ q d : ℝ}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
variable {B : Branch l M β τ A} {hr : 0 ≤ r}
  {X : Slot l M → OutputSeries M}

open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
variable {ρ y K D : ℝ}

variable {F : Entries l M → Series (Letter l M)} {p : Space M × Space2 l M}
  (R : MixedRecipe b y) (hb : 0 < β) (a : Models F b β τ A)
  (h : ‖encode l M y (p,0)‖ < 1)
variable (k : AnchoredCost F hr K (placeAt l M))

include k in
lemma charge_mark (i : Slot l M) :
    cost (w (mixedAt l M) hr {anchor l M i.1})
      (YMCS.SeriesGradient.marked (mixedRows R F) (.inl i)) ≤ K := by
  have h := marked_price (.inl i) (mixedRows R F) (mixedAt l M) hr (placeAt l M)
  rw [show mixedAt l M (.inl i) = loc i from rfl] at h
  change cost (w _ _ {loc i}) _ ≤ _
  refine h.trans (le_trans ?_ (k i))
  refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have z := AbsoluteComposition.move (mixedAt l M) (add_nonneg hr hr)
    (marks l M) (add_nonneg hr hr) {placeAt l M j} id (F j) (mixRows R l M)
    (fun _ _ => le_rfl) (mix_price R (add_nonneg hr hr))
  rw [Set.image_id] at z
  exact z

def weightAt (r K : ℝ) (i j : Slot l M) :=
  Real.exp (-r * dist (anchor l M i.1) (anchor l M j.1)) * K

include k
theorem kernel_spatial (i j : Slot l M) :
    cost (w (mixedAt l M) (show 0 ≤ r/2 by positivity) {anchor l M j.1}) (entryKernel R F i j) ≤ weightAt (r/2) K i j := by
  have u : 0 ≤ r/2 := by positivity
  have m := partial_bound (YMCS.SeriesGradient.marked (mixedRows R F) (.inl i)) (.inl j)
    (mixedAt l M) u (anchor l M i.1)
  refine m.2.trans ?_
  simp only [mixedAt,Sum.elim_inl,loc,weightAt,dist_comm (anchor l M j.1)]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  have e := charge_mark R k i
  have f : ∀ {s : ℝ} (hs : 0 ≤ s), s = r →
      cost (w (mixedAt l M) hs {anchor l M i.1})
        (YMCS.SeriesGradient.marked (mixedRows R F) (.inl i)) ≤ K := by
    intro s hs a
    subst s
    exact e
  exact f _ (add_halves r)

theorem kernel_charge (i j : Slot l M) :
    ‖entryKernel R F i j‖ ≤ weightAt (r/2) K i j :=
  (boundNorm _ _).trans (kernel_spatial R k i j)

theorem kernel_value {z : MixedIndex l M → ℝ} (w₀ : ‖z‖ < 1)
    (i j : Slot l M) :
    |(evaluateReal (entryKernel R F i j) z).re| ≤ weightAt (r/2) K i j := by
  rw [eval_eq _ _ (lift_point w₀)]
  exact (Complex.abs_re_le_norm _).trans ((contract _ _).trans (kernel_charge R k i j))

theorem kernel_difference {z : MixedIndex l M → ℝ} (w₀ : ‖z‖ < 1/2)
    (i j : Slot l M) :
    |(evaluateReal (entryKernel R F i j) z).re - (evaluateReal (entryKernel R F i j) 0).re|
      ≤ weightAt (r/2) K i j * ‖z‖ := by
  rw [← Complex.sub_re]
  have a₀ := Forest.lipschitz_read (entryKernel R F i j) w₀ (v := 0) (by norm_num)
  rw [sub_zero] at a₀
  exact (Complex.abs_re_le_norm _).trans (a₀.trans
    (mul_le_mul_of_nonneg_right (kernel_charge R k i j) (norm_nonneg _)))

end
end YMCS.Torus.Vacuum.Slice.Continuation

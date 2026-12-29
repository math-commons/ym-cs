import SeriesWords

open Finset Filter
namespace YMCS.MeanSeries
open YMCS.AbsoluteSeries YMCS.Evaluation YMCS.Torus YMCS.Torus.Vacuum
open scoped Classical
noncomputable section
variable {J : Type*} [AddCommMonoid J] {M : Shape} {l : ℕ+}

open Cells Prediction Schur.Estimate

lemma read_mean {v : Value J} {L : Edges J (fine l M)} {U : Field (fine l M)}
    (h : ReadAt v L U) (y : Site M) (i : Axis) :
    read v (meanWord l M L y i) = avg (grid l M).w
      (fun r => ((links U).along (start l y) (staple l i r)).val) := by
  ext a b
  have e (r : Seeds l) := congrArg (fun B : Block => B a b)
    (read_word h (start l y) (staple l i r))
  simp only [read,Matrix.map_apply] at e
  simp only [read,meanWord,Matrix.map_apply,Matrix.smul_apply,Matrix.sum_apply,
    map_smul,map_sum,e,Complex.real_smul,avg,Matrix.of_apply,grid,Complex.ofReal_inv,
    Complex.ofReal_natCast,mul_sum]

theorem predictor {L : Edges J (fine l M)} {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ x i, Near (L x i) a) (small : 26 * l.val * a ≤ 1/32) :
    ∃ B : Site M × Axis → Two (A J),
      (∀ e, Near (B e) (130 * l.val * a)) ∧
      ∀ (v : Value J) (U : Field (fine l M)), ReadAt v L U →
      ∀ e, read v (B e) = (Vacuum.predict l M U e).val := by
  have near (e : Site M × Axis) := mean_near (l := l) (M := M) ha h (by linarith) e.1 e.2
  choose z hz hn using fun e => normalize (near e) small
  refine ⟨fun e => (1+z e) • meanWord l M L e.1 e.2,
    fun e => (hn e).mono (by linarith),?_⟩
  intro v U hu e
  have q : QuaternionForm (read v (meanWord l M L e.1 e.2)) := by
    rw [read_mean hu]
    apply average_mem
    intro j
    simp [grid]
  have k := read_normalized v ((near e).mono small) (hz e) q
    ((links U).along (start l e.1) (TreeQuotient.segment e.2 l.val)).val
  rw [read_mean hu] at k
  exact k

/-- Entrywise coefficient sums. Radius or position factors may already
be absorbed in the input letters. The total finite alphabet is arbitrary. -/
theorem absolute_prediction {L : Edges J (fine l M)} {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ x i, Near (L x i) a) (small : 26 * l.val * a ≤ 1/32) :
    ∃ B : Site M × Axis → Two (A J),
      (∀ e i j, ∑' m, ‖entry m (B e i j - (1:Two (A J)) i j)‖ ≤ 130 * l.val * a) ∧
      ∀ (v : Value J) (U : Field (fine l M)), ReadAt v L U →
      ∀ e, read v (B e) = (Vacuum.predict l M U e).val := by
  obtain ⟨B,hb,he⟩ := predictor (M := M) (l := l) ha h small
  exact ⟨B,fun e i j => (absolute _).2.trans (hb e i j),he⟩

end
end YMCS.MeanSeries

import LogSchedule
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

open Comparison
variable {T : Axis → Series Axis}

open MeasureTheory
open Forest (LawIndex component Profile)
variable {δ ε m H : ℝ} {u : Sequence l τ hr m t}
  {N : Shape} {β₀ : ℝ} {k : ℤ} {cuts : ℕ → ℝ}
  {n : ℕ} {E : Branch l M β τ A} {J : Laws (fine l M)}


def restrictLog (d : ℝ) (G : Dens M) := fun i => dilate d (G i)

theorem radial_price {J : Type} (w : Weight (J →₀ ℕ)) (G : Series J) (p : 0 < d) (e : d ≤ 1) :
    cost w (dilate d G) ≤ cost w G := by
  have a : fromDegree 0 G = G := by
    apply Degrees.same
    intro i
    rw [fromDegree,select_entry,if_pos (Nat.zero_le _)]
  simpa only [a,pow_zero,one_mul] using dilate_cost p.le e w G 0

lemma read_radial (p : 0 < d) (e : d ≤ 1)
    (u : AngleSlot M → ℝ) (hu : Propagation.Box u) (G : OutputSeries M) :
    evaluateReal (dilate d G) u = evaluateReal G (d • u) := by
  rw [eval_eq _ _ hu,eval_eq _ _ (scale_box u hu p e),dilate_read p.le e,
    on_ray _ _ _ (scale_box u hu p e)]

lemma raw_radial (u : AngleSlot M → ℝ) (p : 0 < ρ) :
    atField ρ ((b/ρ) • u) = atField b u := by
  rw [← radial_at,mul_div_cancel₀ _ p.ne']

def FitsIn (v w : Ledger) := v.ρ ≤ w.ρ ∧ v.r ≤ w.r ∧ w.K ≤ v.K

theorem HasLog.restrict {v w : Ledger} {U : Field M → ℝ} {I : Laws M}
    (z₀ : HasLog w U I) (e : FitsIn v w) : HasLog v U I := by
  have p := div_pos v.pos w.pos
  have q := (div_le_one w.pos).mpr e.1
  intro i
  obtain ⟨c,G,h,j⟩ := z₀ i
  refine ⟨c,restrictLog (v.ρ/w.ρ) G,?_,j.1,?_⟩
  · exact fun x => (radial_price _ _ p q).trans
      ((lower_price _ _ _ e.2.1 _ _).trans ((h x).trans e.2.2))
  intro u hu
  have x := j.2 _ (scale_box u hu p q)
  rw [raw_radial _ w.pos] at x
  simp only [YMCS.SeriesGradient.total,restrictLog,read_radial p q _ hu]
  exact x

end
end YMCS.Torus.Vacuum.Slice.Continuation

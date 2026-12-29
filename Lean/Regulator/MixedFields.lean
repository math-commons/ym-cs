import MixedRows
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

open WilsonFree (Six take)
variable (R : MixedRecipe b y) (v : MixedIndex l M → ℝ) (hv : Propagation.Box v)

def frozen (v : MixedIndex l M → ℝ) := jointCL l M (v ∘ Sum.inr)
def kicked (v : MixedIndex l M → ℝ) := ScoreRows.vector (l := l) (M := M) (v ∘ Sum.inl)

lemma direct_part (h : 0 < b) :
    (b • jointCL l M (mixValue v y b)).1 = y • (frozen v).1 := by
  ext e i
  change b * (v (.inr (.inr (e,i))) * (y/b)) = y*v (.inr (.inr (e,i)))
  field_simp

include R hv
theorem joint_shift :
    rawPoint (b • jointCL l M (mixValue v y b)).2 =
    displace l M (rawPoint (y • (frozen v).2)) (y • kicked v).ofLp := by
  funext e
  rw [rawPoint,rawPoint,displace]
  simp only [lift,fill]
  split
  · rfl
  next h =>
    let j : Free l M := ⟨e,h⟩
    have f : Propagation.Box (toSix v j) := fun i => hv _
    have a : ((b • jointCL l M (mixValue v y b)).2 j).ofLp =
        Angular.get (mixed (y • toSix v j)) := by
      ext i
      change b * (Angular.get (mixed (y • toSix v j)) i/b) = _
      exact mul_div_cancel₀ _ R.input.ne'
    rw [a]
    exact R.back _ f

def mixedEnergy (β τ : ℝ) (A : Field (fine l M) → ℝ) (a : Space M) (x X : Space2 l M) :=
  bare l M τ (normalizedAction β A) (lift a) (rawPoint x) X

variable {F : Entries l M → Series (Letter l M)}
def mixedRows (R : MixedRecipe b y) (F : Entries l M → Series (Letter l M)) :=
  fun j => subst (F j) (mixRows R l M)

theorem mixed_read (hb : 0 < β) (a : Models F b β τ A) :
    YMCS.SeriesGradient.total (mixedRows R F) v =
      (mixedEnergy β τ A (y • (frozen v).1) (y • (frozen v).2) (y • kicked v) : ℂ) := by
  have h := mix_box R v hv
  have e : YMCS.SeriesGradient.total (mixedRows R F) v =
      (ScoreRows.energy l M β τ A (b • jointCL l M (mixValue v y b)) : ℂ) := by
    rw [← a _ h]
    refine sum_congr rfl fun i _ => ?_
    rw [← eval_eq _ _ h]
    exact apply_rows (ImplicitRows.row_norm _ _ _ _ (mix_price R (le_refl 0)))
      hv h (mix_read R v hv) _
  rw [e,ScoreRows.energy,testCost,mixedEnergy,as_charge hb,direct_part v R.input,joint_shift R v hv]

end
end YMCS.Torus.Vacuum.Slice.Continuation

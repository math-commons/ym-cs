import MovingLink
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
abbrev MixedIndex (l : ℕ+) (M : Shape) := Slot l M ⊕ Letter l M
def mixedAt (l : ℕ+) (M : Shape) : MixedIndex l M → Scaled l M :=
  Sum.elim loc (marks l M)
variable (R : MixedRecipe b y)

def pairIndex (j : Free l M) (i : Six) : MixedIndex l M :=
  if i.1 then .inl (j,i.2) else .inr (.inl (j,i.2))

def sixRows (j : Free l M) (i : Six) := letter (pairIndex j i) 1
def mixRows (l : ℕ+) (M : Shape) : Letter l M → Series (MixedIndex l M) :=
  Sum.elim (fun i => subst (R.coeff i.2) (sixRows i.1))
    (fun i => letter (.inr (.inr i)) (y/b))

variable (v : MixedIndex l M → ℝ) (hv : Propagation.Box v)

def toSix (j : Free l M) : Six → ℝ := v ∘ pairIndex j
def mixValue (y b : ℝ) : Letter l M → ℝ :=
  Sum.elim (fun i => Angular.get (mixed (y • toSix v i.1)) i.2/b)
    (fun i => v (.inr (.inr i)) * (y/b))

lemma sixPrice (hr : 0 ≤ r) (j : Free l M) (i : Six) :
    cost (w (mixedAt l M) hr {anchor l M j}) (sixRows j i) ≤ 1 := by
  rw [sixRows,letter,atomCost]
  rcases i with ⟨_ | _,a⟩ <;> simp [w,Finsupp.support_single,pairIndex,mixedAt,marks,loc]

lemma mix_price (hr : 0 ≤ r) :
    Rows (marks l M) (mixedAt l M) hr 1 (mixRows R l M) := by
  intro i
  cases i with
  | inl i =>
    have s := (controls (mixedAt l M) hr {anchor l M i.1} (fun _ => anchor l M i.1)
      (R.coeff i.2) (sixRows i.1) (fun _ => by simp) (sixPrice hr i.1)).2
    exact s.trans (by simpa using R.bound i.2)
  | inr i =>
    simp only [mixRows,Sum.elim_inr,letter,atomCost]
    simpa [w,Finsupp.support_single,mixedAt,abs_of_pos R.step,abs_of_pos R.input,marks]
      using (div_le_one R.input).mpr R.le

include hv
lemma mix_read (i : Letter l M) :
    evaluate (unitPoint v hv) (mixRows R l M i) = (mixValue v y b i:ℂ) := by
  cases i with
  | inl i =>
    have h : Propagation.Box (toSix v i.1) := fun k => hv _
    have e (k : Six) : evaluate (unitPoint v hv) (sixRows i.1 k) =
        (toSix v i.1 k:ℂ) := by rw [sixRows,letter_eval,mul_one]; rfl
    simp only [mixRows,Sum.elim_inl]
    rw [AbsoluteComposition.eval (mixedAt l M) (le_refl 0) {anchor l M i.1}
      (fun _ => anchor l M i.1) (R.coeff i.2) _ (fun _ => by simp)
      (sixPrice (le_refl 0) i.1) _ (unitPoint _ h)
      (fun k => by rw [e,unitPoint,Occurrence.point])]
    exact R.value i.2 _ h
  | inr i => simp [mixRows,mixValue,letter_eval]

include R in
lemma mix_box : Propagation.Box (mixValue v y b) := by
  intro i
  have h := (contract (unitPoint v hv) (mixRows R l M i)).trans
    ((boundNorm _ _).trans (mix_price R (le_refl 0) i))
  change ‖evaluate _ _‖ ≤ 1 at h
  rw [mix_read R v hv,Complex.norm_real,Real.norm_eq_abs] at h
  exact h

end
end YMCS.Torus.Vacuum.Slice.Continuation

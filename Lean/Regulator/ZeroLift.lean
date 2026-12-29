import ZeroEmbedding
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
namespace ScoreRows
variable {F : Space2 l M → ℝ} (W : Form F)
variable {r α D : ℝ} (hr : 0 ≤ r)

open YMCS.AnalyticHistory
variable {β τ : ℝ} {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    (B : Branch l M β τ A) {σ t R K : ℝ}

open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
namespace Propagation
variable {ρ δ b E : ℝ} (h : 0 < r)

namespace Conversion
open Angular
variable (φ : Angular.R → Angular.R) (j : Axis)

variable {T : Fields M} {U : Fields (fine l M)} {d c D₀ : ℝ} {X : Displacement l M}
  {P : Background l M} {L : Lift l M}

variable {s z : ℝ} (hs : 0 ≤ s) (rate : s ≤ r*(1/l.val))
  (root : Moment (anchor l M) (HighForm.root W.symm) r D)
  (hz : 0 ≤ z) (room : 3*D*z ≤ 1/2)


variable {Q : Lift l M}
  (f : Rows (marks l M) (rawMark l M) hr (1/2) (packed X T))
  (v : accepts hr δ Q) (tiny : δ ≤ 1/4)
  (g : Rows (fineMark (fine l M)) (fineMark (fine l M)) hr c U) (ce : c ≤ 1/4)

variable (u : InputValue M)

lemma same_values {I J E : Type} {A : I → Series J} {B : I → Series E}
    {x : Value (J →₀ ℕ)} {y : Value (E →₀ ℕ)}
    (a : ∀ i, ‖A i‖ ≤ 1) (b : ∀ i, ‖B i‖ ≤ 1)
    (f : ∀ i, evaluate x (A i) = evaluate y (B i)) (F : Series I) :
    evaluate x (subst F A) = evaluate y (subst F B) := by
  let g := YMCS.Occurrence.character (fun i => evaluate y (B i)) (fun i =>
    (contract _ _).trans (b i))
  have h (i) : evaluate y (B i) = g.atM (Finsupp.single i 1) :=
    by unfold g; rw [YMCS.Occurrence.point]
  have c {Z : Type} (T : I → Series Z) (z : Value (Z →₀ ℕ)) (k : ∀ i, ‖T i‖ ≤ 1)
      (e : ∀ i, evaluate z (T i) = g.atM (Finsupp.single i 1)) :
      evaluate z (subst F T) = evaluate g F :=
    AbsoluteComposition.eval (fun _ => ()) le_rfl Set.univ (fun _ => ()) F T
      (fun _ => Set.mem_univ _) (fun i => by rw [flat]; exact k i) _ _ e
  exact (c A x a (fun i => (f i).trans (h i))).trans (c B y b h).symm

include hr hs root rate hz room f
lemma turn_zero (i : AngleSlot (fine l M)) :
    evaluate (atZero u l) (turn (z := z) W Q X T i) = evaluate u (pass Q X T i) :=
  same_values (row_norm _ _ _ _ (joined_bound W hr hs rate root hz room f))
    (fun i => (row_norm _ _ _ _ f i).trans (by norm_num)) (joined_zero W u) _

include v tiny
omit hs root rate hz room tiny in
lemma pass_bound :
    close hr δ (pass Q X T) := by
  intro i
  exact (move_cost _ _ _ _ _ f).trans (reduce_rate (add_nonneg hr hr) hr
    (by linarith : r ≤ r+r) v i)

omit root hz room in
theorem updated_zero {Y : Changes l M}
    (y : Rows (expand ∘ marks l M) (mix l M) hs (1/2) Y)
    (zero : ∀ i, evaluate (atZero u l) (Y i) = 0) (i : AngleSlot (fine l M)) :
    evaluate (atZero u l) (updated Q X T U Y i) = evaluate u (canonical (pass Q X T) U i) := by
  have r₁ := raw_price hr hs rate f v y
  have r₂ := pass_bound hr f v
  have n (j : Letter l M) :
      evaluate (atZero u l) (trialRows X T Y j) = evaluate u (packed X T j) := by
    rw [trialRows,map_add,zero,add_zero,external_zero]
  have k (j : AngleSlot (fine l M)) :
      evaluate (atZero u l) (rawRows Q X T Y j) = evaluate u (pass Q X T j) :=
    same_values (row_norm _ _ _ _ (trial_price hr hs rate f y))
      (fun i => (row_norm _ _ _ _ f i).trans (by norm_num)) n _
  have d := same_values (fun i => (row_norm _ _ _ _ r₁ i).trans (by linarith : δ ≤ 1))
    (fun i => (row_norm _ _ _ _ r₂ i).trans (by linarith : δ ≤ 1)) k (U i)
  rw [updated,canonical,map_smul,map_smul,map_add,map_add,k,d]

theorem raised_zero (i : AngleSlot (fine l M)) :
    evaluate (atZero u l) (raised W z Q X T U i) = evaluate u (canonical (pass Q X T) U i) :=
  updated_zero hr hs rate f v tiny u (noise_bound W hs rate root hz room) (no_noise W u) i

end Conversion
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice

import WhitenedRows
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


def expand (x : Scaled l M) := locate x.get

include rate in
lemma expanding (x y : Scaled l M) :
    s * dist (expand x) (expand y) ≤ r * dist x y := by
  change _ ≤ r * dist (resize (1/l.val) (expand x)) (resize (1/l.val) (expand y))
  rw [YMCS.Ward.Path.scaled (by positivity),← mul_assoc]
  exact mul_le_mul_of_nonneg_right rate dist_nonneg

def ext (i : AngleSlot M) : Series (Letter l M) := letter (Sum.inr i) 1
def int (i : Slot l M) : Series (Letter l M) := letter (Sum.inl i) 1

def noise (z : ℝ) : Letter l M → Series (Letter l M) :=
  Sum.elim (fun i => subst (whitened W z i.1 i.2) int) (0 : AngleSlot M → Series (Letter l M))

def joined (z : ℝ) (X : Displacement l M) (T : Fields M) (i : Letter l M) :=
  subst (packed X T i) ext + noise W z i

lemma outer :
    Rows (expand ∘ rawMark l M) (mix l M) hs 1 ext := by
  intro i
  rw [ext,letter,atomCost]
  simp [w,Finsupp.support_single,mix,TwoFields.mark,TwoFields.corners,rawMark,
    expand,Slice.corner,scaledSite,AnalyticHistory.tail,resize,locate]

lemma inner :
    Rows (markAt l M) (mix l M) hs 1 int := by
  intro i
  rw [int,letter,atomCost]
  simp [w,Finsupp.support_single,mix,TwoFields.mark]

include root rate hz room
lemma noise_bound :
    Rows (expand ∘ marks l M) (mix l M) hs (1/2) (noise W z) := by
  rintro (i|i)
  · have e := move (mix l M) hs (markAt l M) hs {markAt l M i} id
      (whitened W z i.1 i.2) int (fun _ _ => le_rfl) (inner hs)
    rw [Set.image_id] at e
    exact e.trans ((white_bound W hs rate root hz _ _).trans room)
  simp [noise,zeroCost]

include hr in
lemma joined_bound (f : Rows (marks l M) (rawMark l M) hr (1/2) (packed X T)) :
    Rows (expand ∘ marks l M) (mix l M) hs 1 (joined W z X T) := by
  intro i
  have e := move (mix l M) hs (rawMark l M) hr {marks l M i} expand
    (packed X T i) ext (expanding rate) (outer hs)
  rw [Set.image_singleton] at e
  exact (addCost _ _ _).trans ((add_le_add (e.trans (f i))
    (noise_bound W hs rate root hz room i)).trans (by norm_num))

end Conversion
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice

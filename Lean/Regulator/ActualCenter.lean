import SelectedSeries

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

variable {η D₀ : ℝ} (P : Background l M) (U : Joint l M)
  (u : AngleSlot M → ℝ) (x : Slot l M → ℝ)
  (Y : Displacement l M)


variable (G : Dens (fine l M))

namespace Assembly
variable {c : ℝ} (L : Lift l M)

variable {θ : ℝ} (H : Form (bare l M τ (normalizedAction β A) 1 1))
  (old : Solved τ (fine l M) β C A)

variable {J : (AngleSlot (fine l M) → ℝ) → ℂ}
    (s : 0 < ρ) (e : ρ ≤ 1)

variable (p : 0 < σ) (u₀ : 64*σ ≤ 1)

namespace Moving
variable (i j k : Slot l M)

variable (cap : Reference P L D h R D₀ δ) (f : LocalScore H P)
    (small : R*ρ ≤ δ/2) (d : LocalData B (adjusted P L ρ) G t η)
    (a : 0 < η) (m : 0 < t) (v : Describes t β A G)
    (g : Moment (anchor l M) (inverse H) r D)

variable {X Z : Displacement l M}
    (v₁ : Carries h K ρ t β A G)
    (st : ClosedStep H (adjusted P L ρ) (inherited (adjusted P L ρ).angled G)
       X Z h (3*R) D₀ K ρ)
    (hl : 2 ≤ l.val)
    (ok : Ready (3*R) D₀ (max K (2*(3*R))) ρ)

include cap e small g v₁ hl ok in
lemma force_price : Rows loc (marks l M) h.le (1/8)
    (forceAt (adjusted P L ρ) G H) := by
  have c := control h P L ok.positive e cap small ok.room
  have v₂ : pays h.le (max K (2*(3*R))*ρ^3) (tail G) := fun i =>
    (v₁.2 i).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by have := ok.positive; positivity))
  have b := joint_step h _ c ok hl v₂
  rw [Propagation.twice] at b
  have z := extra_cost H h _ g le_rfl c ok b
  intro i
  exact (addCost _ _ _).trans ((add_le_add (c.source i) (z i)).trans
    (by linarith [ok.force,ok.room]))

include cap f e small d old m a g v₁ hl ok st in
theorem actual_center : ReadsCenter B t (rawSeries B t η X) := by
  have w := trial_from_input B _ G old v₁.1 d (adjusted_box h P L ok.positive e cap small)
  have p := (Schur.history (tower_properties (data old).2.1).1).1
  exact center_read H h.le B _ _ X m a p w (score_scale H P ok.positive e L f)
    (force_price h P G L H e cap small g v₁ hl ok)
    (fun i => (st.1.shifted i).trans (ok.room.trans (by norm_num))) st.1.full

def upper (l : ℕ+) (r D R : ℝ) := Real.sqrt (2*highShell l r*R*D)

include st ok m a in
theorem center_price (o : Window l r D D₀ R η)
    (b : ∀ j, derivativeRow (response B) r j ≤ E) :
    Rows loc (rawMark l M) h.le (t*(E + upper l r D R / 8)) (rawSeries B t η X) := by
  have n : η ≤ upper l r D R := Real.le_sqrt_of_sq_le o.2.2.2
  have q := ok.positive
  have z := ok.base
  intro i
  refine (raw_price h.le B X m a st.1.shifted b i).trans ?_
  rw [div_eq_mul_inv]
  have w : 2*(3*R*ρ) ≤ (8:ℝ)⁻¹ := by simpa only [one_div] using ok.room
  have k : 0 ≤ 2*(3*R*ρ) := by positivity
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul n w k (a.le.trans n))) m.le

end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice

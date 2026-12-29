import ScaledScore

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

variable (old : Solved τ (fine l M) β C A)
  (H : Form (bare l M τ (normalizedAction β A) 1 1))
  (bound : Moment (anchor l M) (inverse H) α D) (e : r ≤ α)
  (s : Ready R D₀ K ρ)
  (c : Controlled P D h R D₀ ρ)
  (hl : 2 ≤ l.val)


def Carries (h : 0 < r) (K ρ t β : ℝ) (A : Field M → ℝ) (V : Dens M) :=
  Describes t β A V ∧ pays h.le (K*ρ^3) (tail V)

lemma twice (S : Lift l M) :
    inherited S (tail G) = inherited S G := by
  have idempotent (x : Series (AngleSlot (fine l M))) :
      fromDegree 5 (fromDegree 5 x) = fromDegree 5 x := by
    apply Degrees.same
    intro m
    simp only [fromDegree,select_entry]
    split <;> simp
  funext i
  simp only [inherited,tail,idempotent]

include bound e s c hl
theorem physical_step (tiny : 0 < t) (a : 0 < η) (score : LocalScore H P)
    (d : LocalData B P G t η) (old : Solved τ (fine l M) β C A)
    (v : Carries h K ρ t β A G) :
    ∃ X Z, ClosedStep H P (inherited P.angled G) X Z h R D₀ K ρ ∧
      Carries h K ρ t (β/l.val) B.output (result P (inherited P.angled G) X) := by
  have b := joint_step h P c s hl v.2
  rw [twice] at b
  obtain ⟨X,Z,u,f⟩ := tail_step H h P bound e c s b
  refine ⟨X,Z,⟨u,f⟩,?_,f⟩
  obtain ⟨δ,_,t,_,j⟩ := c.lift
  have q := trial_from_input B P G old v.1 d (fun i => (row_norm _ _ _ _ j i).trans t)
  have g := extra_cost H h P bound e c s b
  have p := (Schur.history (tower_properties (data old).2.1).1).1
  refine describes H h.le B P _ X tiny a p q score ?_
    (fun i => (u.shifted i).trans (s.room.trans (by norm_num))) u.full
  intro i
  exact (addCost _ _ _).trans ((add_le_add (c.source i) (g i)).trans
    (by linarith [s.force,s.room]))

end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice

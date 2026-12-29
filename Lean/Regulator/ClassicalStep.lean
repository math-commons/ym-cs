import PolynomialData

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

variable {D₀ : ℝ} (P : Background l M)
  (g : Moment (anchor l M) (inverse W) α D) (e : r ≤ α)
  (c : Controlled P D h R D₀ ρ) (s : Ready R D₀ K ρ)
  {V : Dens (fine l M)} {U : Joint l M}


def ClosedStep (U : Joint l M) (X Z : Displacement l M) (h : 0 < r) (R D₀ K ρ : ℝ) :=
  Pair loc (rawMark l M) h.le (R*ρ) (D₀*(K*ρ^3)) P.force (extra W P.coefficient U)
    (half M) X Z ∧ pays h.le (K*ρ^3) (newTail P U X)

include c s
lemma joint_step (hl : 2 ≤ l.val) (w : pays h.le (K*ρ^3) V) :
    jointPays (add_nonneg h.le h.le) (K*ρ^3/4) (inherited P.angled V) := by
  obtain ⟨δ,u,t,r₀,f⟩ := c.lift
  have k : 0 ≤ K := by linarith [s.initial,s.base]
  have z := s.positive
  have n : 0 ≤ K*ρ^3 := by positivity
  intro x
  exact (propagate h.le hl u t f n w x).trans
    ((mul_le_mul_of_nonneg_right r₀ n).trans_eq (by ring))

include g e
theorem tail_step (b : jointPays (add_nonneg h.le h.le) (K*ρ^3/4) U) :
    ∃ X Z, ClosedStep W P U X Z h R D₀ K ρ := by
  have t : Rows (rawMark l M) (rawMark l M) h.le (1/2) (half M) :=
    inputs h.le (by norm_num) le_rfl
  have v := extra_cost W h P g e c s b
  have z := s.positive
  have j := s.base
  have k : 0 ≤ K := by linarith [s.initial]
  have n : 0 ≤ D₀*(K*ρ^3) := mul_nonneg s.charge (by positivity)
  obtain ⟨X,Z,a⟩ := ClassicalTail.compare _ _ _ c.source v t n s.force s.room
  refine ⟨X,Z,a,?_⟩
  intro x
  rw [same_cost h.le l]
  have f := c.base Z a.unshifted a.base x
  rw [same_cost h.le l] at f
  have q := reduced_price h.le b x
  exact (next_bound _ _ _ _ _ _ _ _ (mul_pos j z) s.room n t a
    (c.quadratic x) (c.remainder x) 5 f q).trans s.cost

theorem advance (hl : 2 ≤ l.val) (w : pays h.le (K*ρ^3) V) :
    ∃ X Z, ClosedStep W P (inherited P.angled V) X Z h R D₀ K ρ :=
  tail_step W h P g e c s (joint_step h P c s hl w)

end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice

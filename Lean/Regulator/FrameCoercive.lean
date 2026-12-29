import FrameHistory
set_option autoImplicit false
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
variable {B : Branch l M β τ A} {a₁ : ℝ} {hr : 0 ≤ a₁}
  {X : Slot l M → OutputSeries M}

open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
variable {ρ y K D : ℝ}

open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
variable {z : ℝ} {Y : Displacement l M} {V Z : SeriesMat l M}
  {L : JointLift l M} {u : AngleSlot M → ℝ} {x : Slot l M → ℝ}

variable {m H α Λ δ ε : ℝ} {P : Field (fine l M) → ℝ} {Q : Field M → ℝ}
    {E : Branch l M β τ P}

open Smoothing.MatrixData
open scoped Matrix.Norms.L2Operator
variable {R₀ c : ℝ} {u₁ v₁ a : ℝ} {D₀ R J : ℝ} {h : 0 < r} {ha : 0 < a}
  {G : Dens (fine l M)} {F : Dens M}
variable {N : Shape} {C₀ : Schur.Cov N} {A₀ : Field N → ℝ} {F₀ : Dens N}
  {n : ℕ} {s L W : ℝ}

/-- One application of the compact predictor, with independent input
and output, on any periodic grid. No stationary field occurs here. -/
def LocalError (l : ℕ+) :=
  ∃ K r : ℝ, 0 ≤ K ∧ 0 < r ∧
  ∀ {M : Shape} {a : ℝ}, 0 < a → a ≤ r → ∀ {v : Space M} {w : Space (fine l M)},
    ‖v‖ ≤ a → ‖w‖ ≤ a/2 → Squares.ErrorAt (lift v) (lift w) (K*a)

theorem SmoothPath.sum {v : Space M} {A : ℝ}
    (p : SmoothPath l τ v A b) (k : 0 ≤ K)
    (inside : ∀ {N : Shape} {x : Space N}, ‖x‖ ≤ d → Forest.flat 1 (lift x))
    (local₀ : ∀ {N : Shape} {a : ℝ}, 0 < a → a ≤ d →
      ∀ {x : Space N} {w : Space (fine l N)}, ‖x‖ ≤ a → ‖w‖ ≤ a/2 →
      Squares.ErrorAt (lift x) (lift w) (K*a)) (j : b ≤ d) :
    ∃ e, Squares.LiftChain l τ (lift v) A e ∧ e ≤ 2*K*b := by
  induction p with
  | bare v i _ => exact ⟨0,.bare _,by positivity⟩
  | step i f w _ id ih =>
    have u := (half_le_self i.le).trans j
    obtain ⟨e,g,h⟩ := ih u
    exact ⟨_,.step g (inside (w.trans u)) (local₀ i j f w) (by positivity) id,by linarith⟩

theorem path_lower (hl : 2 ≤ l.val) (ht : 0 < τ) (e : LocalError l) :
    ∃ d z : ℝ, 0 < d ∧ 0 < z ∧
    ∀ {M : Shape} {v : Space M} {A b : ℝ}, ‖v‖ ≤ b → b ≤ d →
      SmoothPath l τ v A b → z * energy (lift v) ≤ A := by
  obtain ⟨u,p,f⟩ := to_link (show (0:ℝ) < 1/4 by norm_num)
  obtain ⟨K,r,k,g,b⟩ := e
  let m := min r (u/2)
  have v : 2 ≤ 2+τ := by linarith
  refine ⟨min m (1/(1+64*K)),_,by unfold m; positivity,Squares.coercivity_pos v,?_⟩
  intro M x A a s j chain
  have i : ∀ {N : Shape} {y : Space N}, ‖y‖ ≤ m → Forest.flat 1 (lift y) :=
    fun h => tiny_faces (f (h.trans_lt ((min_le_right _ _).trans_lt (half_lt_self p))))
  have t := j.trans (min_le_left _ _)
  obtain ⟨ε,w,y⟩ := chain.sum k i (fun h g => b h (g.trans (min_le_left _ _))) t
  have a₀ := (le_div_iff₀ (by positivity : 0 < 1+64*K)).mp (j.trans (min_le_right _ _))
  exact w.lower hl ht v (by nlinarith) (by linarith [norm_nonneg x]) (i (s.trans t))

end
end YMCS.Torus.Vacuum.Slice.Continuation

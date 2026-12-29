import ReadTrial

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



def bump (x : Slot l M → ℝ) (i : Slot l M) (t : ℝ) := x + t • Pi.single i 1

def highDot (U : Joint l M) (u : AngleSlot M → ℝ) (x : Slot l M → ℝ) (i : Slot l M) :=
  fderiv ℝ (SeriesGradient.total U) ((1/4:ℝ) • argument u x) (Pi.single (.inl i) 1)

lemma arg_bump (i : Slot l M) (t : ℝ) :
    argument u (bump x i t) = argument u x + t • Pi.single (.inl i) 1 := by
  funext j
  rcases j with j|j
  · by_cases f : j = i
    · subst j; simp [argument,bump]
    simp [argument,bump,f]
  simp [argument]

lemma high_deriv (hu : Box u) (hx : Box x) (i : Slot l M) :
    HasDerivAt (fun t => SeriesGradient.total U
      ((1/4:ℝ) • argument u (bump x i t))) ((1/4:ℝ) • highDot U u x i) 0 := by
  have e : HasDerivAt (fun t => (1/4:ℝ) • argument u (bump x i t))
      ((1/4:ℝ) • (Pi.single (.inl i) 1 : Letter l M → ℝ)) 0 := by
    simp_rw [arg_bump]
    exact ((ray_linear (Pi.single (.inl i) 1 : Letter l M → ℝ)).const_add (argument u x)).const_smul (1/4:ℝ)
  have f := (total_read _ U (box_arg u x hu hx)).differentiableAt.hasFDerivAt
  have g : HasFDerivAt (SeriesGradient.total U)
      (fderiv ℝ (SeriesGradient.total U) ((1/4:ℝ) • argument u x))
      ((1/4:ℝ) • argument u (bump x i 0)) := by
    simpa only [bump,zero_smul,add_zero] using f
  have y := g.comp_hasDerivAt 0 e
  rw [map_smul] at y
  exact y

lemma local_zero {f : ℝ → ℝ} {d : ℂ} (m : IsLocalMin f 0)
    (a : HasDerivAt (fun t => Complex.ofReal (f t)) d 0) : d = 0 := by
  have b : HasDerivAt f d.re 0 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ a
  exact (a.unique (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt _ b)).trans
    (by rw [m.hasDerivAt_eq_zero b,map_zero])

end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice

import DeckLogRead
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
variable {B : Branch l M β τ A} {r₁ : ℝ} {hr : 0 ≤ r₁}
  {X : Slot l M → OutputSeries M}

open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
variable {ρ y K D : ℝ}


open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
variable {z : ℝ} {Y : Displacement l M} {V Z : SeriesMat l M}
  {L : JointLift l M} {u : AngleSlot M → ℝ} {x : Slot l M → ℝ}

variable {m H α Λ δ ε : ℝ} {P : Field (fine l M) → ℝ} {Q : Field M → ℝ}
    {E : Branch l M β τ P}


open YMCS.SpectralRows YMCS.HighForm

variable (sp : Spectral B t m Λ D q hr Z)
  (pp : 0 < Λ) (nn : 0 ≤ D) (qq : 0 ≤ q)
  (v : Value (AngleSlot M →₀ ℕ)) (O : Op l M)

lemma weighted_identity (i j : Free l M) (c : Axis) :
    Real.exp (r*dist (anchor l M i) (anchor l M j)) *
      |Real.log Λ * pulse j c i c| ≤ |Real.log Λ| := by
  by_cases e : i = j
  · subst j
    simp [pulse,unitAxis]
  simp [pulse,e]

def logBudget (Λ D q : ℝ) := 3*(|Real.log Λ| + diskCost D q*q)

include sp pp nn qq in
theorem log_row_price (e : YMCS.Jacobian.read v Z = mat O)
    (b : O.IsSymmetric) (k : Bounds O (Λ*(1-q)) (Λ*(1+q))) (i j : Free l M) :
    Real.exp (r₁*dist (anchor l M i) (anchor l M j)) *
      ∑ c : Axis, |applyReal b Real.log (pulse j c) i c| ≤ logBudget Λ D q := by
  rw [mul_sum]
  let w := Real.exp (r₁*dist (anchor l M i) (anchor l M j))
  have p : 0 ≤ w := (Real.exp_pos _).le
  refine (sum_le_sum (g := fun _ => |Real.log Λ| + diskCost D q*q) ?_).trans ?_
  case refine_2 => simp [Axis,logBudget,mul_add]
  intro c _
  have a := weighted_entry v sp.log (i,c) (j,c)
  rw [read_wide_log sp pp nn qq v O e b k,mat,Matrix.of_apply,Complex.norm_real,
    Real.norm_eq_abs,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,
    PiLp.sub_apply,PiLp.smul_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul] at a
  have u := weighted_identity (Λ := Λ) (r := r₁) i j c
  refine le_trans ?_ (add_le_add u a)
  dsimp only [loc]
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ p
  have t := abs_sub_abs_le_abs_sub (applyReal b Real.log (pulse j c) i c)
    (Real.log Λ * pulse j c i c)
  rw [abs_sub_comm] at t
  linarith only [t]

end
end YMCS.Torus.Vacuum.Slice.Continuation

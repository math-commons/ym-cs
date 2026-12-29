import PreviousRows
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

open ScoreRows.Propagation.Assembly.Moving (SeriesMat geo)
variable {F : Entries l M → Series (Letter l M)} {E : Branch l M β τ A}
    {α m H : ℝ} {s : Layer t}
open ScoreRows.Propagation.Assembly.Moving (Op mat apply_op)
variable {Z V : SeriesMat l M} {z δ : ℝ} {g : 0 < r}
  {P : MatrixAllowance l r m H s} (j : Realization g P B E)
  (u : AngleSlot M → ℝ) (x : Slot l M → ℝ) (hu : Propagation.Box u) (hx : Propagation.Box x)
variable (p : 0 < t) (a : t ≤ 1/2) (f : HighFits P d z δ)
  (h : YMCS.KernelRows.Rows (geo l M P.ha.le) V P.rootFee)
  (O : Op l M) (ev : YMCS.Jacobian.read (unitPoint u hu) V = mat O)

variable (pr : 0 < ρ) (room : s.b*δ ≤ ρ)
  {G : Dens (fine l M)} {μ ν : ℝ} {hn : 0 ≤ ν} {hm : 0 ≤ μ}

def mixAt (E : Branch l M β τ A) (s : Layer t) (y d z ρ : ℝ) (O : Op l M)
    (u : AngleSlot M → ℝ) (x : Slot l M → ℝ) :=
  (s.b/ρ) • mixValue (argumentAt E s y d z O u x) y s.b

namespace Realization
include hu hx p a f h ev
theorem previous_read (i : Letter l M) :
    evaluate (unitPoint _ (glue_box u x hu hx)) (j.previous V d z ρ i) =
      (mixAt E s P.y d z ρ O u x i:ℂ) := by
  have b₀ := j.argument_box u x hu hx p a f h O ev
  have hh := glue_box u x hu hx
  have b₁ := apply_rows
    (fun i => (ImplicitRows.row_norm _ _ _ _ (j.together_price p a f h) i).trans f.2.2.2.2.1)
    hh b₀ (j.together_read u x hu hx p f O ev) (mixRows P.recipe l M i)
  rw [eval_eq _ _ hh,eval_eq _ _ b₀,mix_read] at b₁
  rw [previous,map_smul,b₁,mixAt,Pi.smul_apply,smul_eq_mul,Complex.real_smul,Complex.ofReal_mul]

include j pr room in
theorem previous_box : Propagation.Box (mixAt E s P.y d z ρ O u x) := by
  intro i
  have g₀ := ImplicitRows.row_norm _ _ _ _ (j.previous_price p a f h pr room) i
  have q₀ := (contract (unitPoint _ (glue_box u x hu hx)) _).trans g₀
  change ‖evaluate _ _‖ ≤ 1 at q₀
  rw [j.previous_read u x hu hx p a f h O ev,Complex.norm_real,Real.norm_eq_abs] at q₀
  exact q₀

include j pr
theorem previous_link :
    rawPoint (ρ • jointCL l M (mixAt E s P.y d z ρ O u x)).2 =
      displace l M (E.center (outputLink s d u)) (jump O z x).ofLp := by
  have k := decode_point P.recipe.step (basePoint E (outputLink s d u),jump O z x)
  have a₂ := congrArg Prod.snd (congrArg Prod.fst k)
  have a₃ := congrArg Prod.snd k
  simp only [Prod.smul_snd] at a₂ a₃
  have c := interior_region (P.contained p f.1 f.2.1 hu)
  rw [mixAt,map_smul,smul_smul,mul_div_cancel₀ _ pr.ne',
    joint_shift P.recipe _ (j.argument_box u x hu hx p a f h O ev)]
  unfold argumentAt
  rw [a₂,a₃,basePoint,outputLink,center_read j.choice c]
end Realization

end
end YMCS.Torus.Vacuum.Slice.Continuation

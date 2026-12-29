import AxialExpansion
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

open Comparison Comparison.Window
open MeasureTheory Angular
open Forest (Profile LawIndex component)
variable {J : Laws (fine l M)} {T : Profile (fine l M)} {W₀ : Comparison.Window l M}

variable {m₁ H₁ : ℝ} {s₁ s₂ : Scale l m₁ H₁} {R : ℝ}
  {S : YMCS.AnalyticHistory.Map (fine l M) M}
  {h : 0 < r} {D₀ δ₀ J₀ D₁ D₂ μ ν θ : ℝ}
open Propagation.Assembly.Moving.Sequence (Level Prefix Coupled Sub)

open YMCS.Ward YMCS.Vertices
open Propagation.Assembly.Moving.Sequence
open Retained
variable {A₀ : Frame.Chart} {v w : Level} {U U' : Sub v w} {n : ℕ}
  {k : ℤ} {cuts : ℕ → ℝ} {N : Shape} {β₀ d₀ ξ L₀ T₀ : ℝ} {T₁ : Parameters}

namespace Combined
variable {j : ℤ} {C₁ : ℝ}

open TwoFields.Coarse (rawHigh highPrice trimRows)

namespace Axial
open TwoFields (Key toll Anchors)
open YMCS.Occurrence (power)
variable {s : Scale l m H} {I : Type} {p : I → Point (fine l M) 1}
  {G : TwoFields.Source l M I}

open YMCS.RootCount YMCS.PhysicalRows

variable {U₁ U₂ : Array l M} {R₁ R₂ R₃ : JointSource l M}
  {T₂ : Parameters}

variable {R₄ : JointSource l M} {F : LawIndex → JointSource l M}

def weight (R : JointSource l M) (t : ℝ) (x : Slot l M → ℝ) :=
  ((val R t x - val R 0 x).re : ℂ)

def equality (R₁ R₂ : JointSource l M) (t : ℝ) :=
  ∀ᶠ x in 𝓝 0, Complex.exp (weight R₁ t x + val R₂ 0 x) = response R₂ t 0 x

def balanced (F : LawIndex → JointSource l M) (R₄ : JointSource l M) (q : ℝ) :=
  ∀ᶠ x in 𝓝 0, (val R₄ 0 x).re = q * delta (fun i => val (F i) 0 x)

lemma analytic (G : JointSource l M) (b : ℝ) (hx : ‖x‖ < 1) :
    ContDiffAt ℝ ω (val G b) x := by
  have n := (joint_norm (0 : AngleSlot M → ℝ) x).trans_lt
    (max_lt (by simp) hx)
  have y : ContDiffAt ℝ ω (fun v : Slot l M → ℝ => Sum.elim v (0 : AngleSlot M → ℝ)) x :=
    joint_at (f := fun _ => (0 : AngleSlot M → ℝ)) (g := id) contDiffAt_const contDiffAt_id
  refine ContDiffAt.sum fun i _ => contDiffAt_const.mul ?_
  change ContDiffAt ℝ ω (evaluateReal (G i) ∘ (fun v => Sum.elim v (0 : AngleSlot M → ℝ))) x
  exact (analytic_eval (G i) n).comp x y

lemma everywhere (e : equality R₁ R₂ t) (hx : ‖x‖ < 1) :
    Complex.exp (weight R₁ t x + val R₂ 0 x) = response R₂ t 0 x :=
  continue_real (u := fun y => Complex.exp (weight R₁ t y + val R₂ 0 y))
    (v := response R₂ t 0) one_pos (fun _ h =>
      ((Germ.cx (Germ.real ((analytic R₁ t h).sub (analytic R₁ 0 h)))).add
        (analytic R₂ 0 h)).cexp) (fun _ h => (analytic R₂ t h).cexp) e hx

lemma balance_all (e : balanced F R₄ q) (hx : ‖x‖ < 1) :
    (val R₄ 0 x).re = q * delta (fun i => val (F i) 0 x) :=
  continue_real (u := fun y => (val R₄ 0 y).re)
    (v := fun y => q * delta (fun i => val (F i) 0 y)) one_pos
    (fun _ h => Germ.real (analytic R₄ 0 h))
    (fun _ h => contDiffAt_const.mul ((Germ.real (analytic (F .signed) 0 h)).sub
      (((Germ.real (analytic (F .empty) 0 h)).add
        (Germ.real (analytic (F .paired) 0 h))).div_const 2))) e hx

lemma interior [LinearOrder (Free l M)] (a : Tuning s D T₁) (X : Modes l M) :
    ‖sample s T₁ X‖ < 1 := by
  apply (pi_norm_lt_iff one_pos).mpr
  intro i
  have p := positive_high s
  have t := T₁.tp
  rw [Real.norm_eq_abs,sample,atSource,Pi.smul_apply,smul_eq_mul,abs_mul,
    abs_of_pos (by positivity : 0 < T₁.t / scaleHigh s)]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_trans ?_ (OutputRow.kept T₁ univ X i.1))
    (by positivity : 0 ≤ T₁.t / scaleHigh s)) ?_
  · rw [← Real.norm_eq_abs]
    exact PiLp.norm_apply_le _ _
  rw [div_mul_div_comm,div_lt_iff₀ (by positivity),one_mul,mul_comm T₁.t]
  apply mul_lt_mul_of_pos_right _ t
  have e := (div_le_iff₀ T₁.rp).mp T₁.ball
  have g := le_mul_of_one_le_left (t.trans_le T₁.td).le T₁.hc
  have w : T₁.r ≤ scaleHigh s := by
    rw [a.radius,highRadius]
    exact div_le_self p.le (Real.one_le_exp (by norm_num))
  linarith [T₁.rp]

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation

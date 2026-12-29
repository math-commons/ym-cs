import LoopMarkedJetPiece
/-!
# Homogeneous identities from proportional readings on the same high cube
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Metric
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball.Slot
open YMCS.Triple YMCS.Torus.Vacuum
open Cells Slice Slice.Continuation Comparison Prediction
open YMCS.MeanSeries YMCS.Ward.Path
open ScoreRows.Propagation ScoreRows.Propagation.Assembly.Moving
open YMCS.AbsoluteComposition YMCS.Occurrence YMCS.AbsoluteSeries
open YMCS.SpatialCost YMCS.Evaluation YMCS.RowSubstitution
open Stable
variable {l : ℕ+} {M : Shape} {β τ t b ε δ : ℝ} {A : Field (fine l M) → ℝ}
    {E : Branch l M β τ A}
    {m H : ℝ} {s : Scale l m H} {G : Field (fine l M) → ℂ}
    {O : First l M} (src : ExactFirst s E t b ε δ G O)
    {n : ℕ} {J : Type} {x : J → ℂ} (hx : disk x)
    {L : JointLift l M} {ξ : ℝ} {D : AngleSlot (fine l M) → Series (AngleSlot M)}
    {P : Assembly.Smoothing.MatrixData.Potential l M}
    (row : FixedRows s E t b ε δ ξ D P L) (hb : 0 < b)
    (W : CoreForm E t 0)
open Ray

variable {J₁ : Type} {x₁ : J₁ → ℂ} (hx₁ : disk x₁)
    {U : TwoFields.Mixed l M J} {V : TwoFields.Mixed l M J₁} {c : ℂ}
    (g : ∀ X ∈ Gibbs.box (Free l M) (δ/ε),
      BoundMarks.value s ε X x U = c * BoundMarks.value s ε X x₁ V)

include src hx hx₁ g in
theorem homogeneous (X : Modes l M) (hX : X ∈ Gibbs.box (Free l M) (δ/ε)) (d : ℕ) :
    piece s ε x U d X = c * piece s ε x₁ V d X := by
  have hu := high_unit src.source X hX
  let f := 𝓝[≠] (0:ℝ)
  have dom : ∀ᶠ z in f, z ≠ 0 ∧ |z| ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds (0:ℝ) zero_lt_one)] with z hz ez
    exact ⟨hz,by simpa using ez⟩
  have ext (d : ℕ) (w : ∀ᶠ z in f, tail s ε x U X d z = c * tail s ε x₁ V X d z) :
      piece s ε x U d X = c * piece s ε x₁ V d X :=
    tendsto_nhds_unique ((Ray.limit s ε x U X hx hu d).mono_left nhdsWithin_le_nhds)
      ((((Ray.limit s ε x₁ V X hx₁ hu d).mono_left nhdsWithin_le_nhds).const_mul c).congr' (w.mono fun _ he => he.symm))
  apply ext
  induction d with
  | zero =>
    filter_upwards [dom] with z hz
    have s₀ := Ray.drop s ε x U X hx hu 0 (by intro j; omega) hz.2
    have s₁ := Ray.drop s ε x₁ V X hx₁ hu 0 (by intro j; omega) hz.2
    simpa only [pow_zero,one_mul,← s₀,← s₁] using
      (s₀.symm.trans ((g _ (Ray.ball_scale X hX hz.2)).trans (congrArg (c * ·) s₁)))
  | succ d ih =>
    have y := ext d ih
    filter_upwards [dom,ih] with z hz hd
    rw [Ray.split s ε x U X hx hu d hz.2,Ray.split s ε x₁ V X hx₁ hu d hz.2,
      y,mul_add] at hd
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hz.1)
    exact (add_left_cancel hd).trans (mul_left_comm _ _ _)
#print axioms homogeneous
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

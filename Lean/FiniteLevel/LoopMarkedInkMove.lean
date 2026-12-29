import LoopMarkedInkCount
/-!
# Keeping the exact logarithm normalization and incident estimate on a move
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
open YMCS.Marked.XJ.Match.Compatible.LocalLift (SingleChart)
variable {s₀ : Scale l m H}
    {R₀ K₀ : ℝ} {A₀ : Field (fine l M) → ℝ} {E₀ : Vacuum.Branch l M β τ A₀}
    {W₀ : Comparison.Window l M} (mv : Move s₀ s R₀ K₀ t b ε δ E₀ E W₀)
    (stage : Stage M (fine l M) t b D)
    (adm : Slice.Admitted G) (step : PairedStep s E t b ε δ G L O)
    {C : Fin n → Chart (fine l M) t b} (coh : ∀ i, (C i).Rotates)
    (z : SingleChart t) (ht : 0 < t)
    {σ y ρ w₁ : ℝ} {hσ : 0 ≤ σ} {q : Fin n → Site (fine l M)}

include stage hb z ht in
lemma credit_zero {K : Series (Var (fine l M) n)} {Z : Series (Var M n)}
    (h : ev 0 K = 0) (a : ev 0 Z = 0) : ev 0 (credit D K Z) = 0 := by
  have u : disk (0 : Var M n → ℂ) := by intro; simp
  have x : transport D (0 : Var M n → ℂ) = 0 := by
    funext i
    cases i with
    | inl i => exact Stage.at_zero hb stage z ht _
    | inr => rfl
  have y : mask (angular M n) 0 = 0 := by funext i; simp [mask]
  rw [credit,ev_eq _ u,map_add,← ev_eq _ u,← ev_eq _ u,static_read stage.row u,
    x,h,deposit,ev_cut,y,a,add_zero]

variable (fund : Funded s δ ε y ρ hσ q C D w₁)

include src row hb W mv adm step coh stage z ht fund in
theorem normalized_move [NeZero n] :
    ∃ U : Fin n → Model l M ε δ, (∀ i, Chart.Fits W (C i) (U i)) ∧
    ∀ (a c : Fin n → Color) (T : Series (Var (fine l M) n)),
      MixedPrice l hσ q T (y*w₁) → ∃ Z : Series (Var M n),
      ev 0 Z = 0 ∧ (∀ i, cost (leaves hσ q i) (touch (labels M i) Z) ≤ price2 s δ*ε^2*w₁) ∧
      MixedPrice l hσ (parents q) (carry D T Z) (y*w₁) ∧
      Calculated q a c U Z hσ (price4 s δ ρ * ε^4 * w₁) ∧
      ∀ K : Series (Var (fine l M) n), Bare K →
        Bare (credit D K Z) ∧ Push s E t b ε δ G L (bundle C a c T K)
          (bundle (stage.pull ∘ C) a c (carry D T Z) (credit D K Z)) := by
  obtain ⟨U,fits,h⟩ := observed_charge src row hb W mv C adm step coh
  refine ⟨U,fits,?_⟩
  intro a c T g
  have e := fund.enabled
  obtain ⟨Z,u,p,r,_⟩ := h a c hσ q (Parcel.list T y) q fund.rate e.le fund.small
    fund.second fund.valid (fun x => (combined_demand hσ q a c fund.matrix e g x).trans
      (by linarith only [fund.space x]))
    (fun i => (mul_le_mul_of_nonneg_left (joint_tariff hσ q a c fund.matrix e g s i)
      zero_le_two).trans fund.reserve) (Parcel.free g.1 y)
  rw [Parcel.restore g.1 e] at u
  refine ⟨Z,u.1,?_,mixed_return hb hσ q a c fund.matrix e g stage fund.quarter z ht fund.large
    fund.slow fund.size fund.small fund.paid mv.returns.forms u p,
    tariff4 hσ q a c fund.matrix e g (physical_disc src.source).2.1 fund.positive r,
    fun K k => ⟨credit_bare stage.row k Z,push_bundle src row hb C a c stage k u⟩⟩

  intro i
  refine le_trans ?_ (tariff2 hσ q a c fund.matrix e g s ε δ fund.small i)
  have j := p i (fun _ => True)
  rwa [show retain (fun _ => True) Z = Z by
    apply YMCS.Degrees.same
    intro k
    rw [retain_entry,if_pos trivial]] at j

#print axioms credit_zero
#print axioms normalized_move
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot


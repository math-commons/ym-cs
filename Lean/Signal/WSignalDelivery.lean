import WSignalRules
/-!
# Uncut comparison inputs from the conditional two-trace expansion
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
open scoped Matrix.Norms.L2Operator
open Matrix NormedSpace

open ScoreRows.Propagation.Assembly
open YMCS.Marked.XJ.Match.Compatible.LocalLift (SingleChart)
open LatticePaths
variable {l : ℕ+} {M N : Shape} {β₀ β τ t b ε δ ξ Z μ₁ H₁ : ℝ}
    {m H R K : ℝ} {s₀ s : Scale l m H}
    {σ : ℝ} {hσ : 0 ≤ σ} {k : ℤ}
    {A : Field (fine l M) → ℝ} {B : Branch l M β τ A}
    {i : ℕ} {G : Dens (fine l M)} {E : Branch l M β τ (candidate i t β A G)}
    {J : Field M → ℂ} {U : (Field N → ℂ) → Field M → ℂ}
    {w₁ B₀ : ℝ}
    {n : ℕ} (C : Panel.Family N n)
    (π₁ : Plan s₀ s R K t b τ δ ξ Z μ₁ H₁ hσ N β₀ k i M β J U)


namespace Signal
open YMCS.Curvature.Block
open scoped RealInnerProductSpace

open PairSum
variable (D : Panel.Family N n) {P : Fin i → MatrixAt (n+n)}
    {r : ℕ} {d : ℕ+} (e : Fin r ≃ Fin (4*(n+n)) × Fin d.val)
    (w : ∀ j k, Choice (C.combine D).rule j k) (wt : Within (n:=n) (o:=n) w)
    (ordinary : (C.combine D).rule = twins n n)

variable {μ κ a₀ A₀ : ℝ}
    (aa : ∃ Z, Realized C π₁ Z) (ab : ∃ Q, Realized D π₁ Q)
    (a : Ready s δ β) (g : 0 ≤ w₁) (po : 0 < b) (hb : b ≤ 1)
    {ub : Fin (n+n) → Axis}
    (mu : 0 < μ) (lrg : 2 ≤ l.val)
    (multi : Multiplicity (C.combine D).origin ub B₀) (b₀ : 0 ≤ B₀)
    (geo : Geometry (C.combine D) w μ κ π₁ a₀)
    (rp : PairSum.Room s δ w₁ β d μ κ B₀ i)
    (out : Panel.Output (C.combine D) π₁ e w₁)
    (tol : ((n+n:ℕ):ℝ) * coupon a₀ * PairSum.rowFee s δ β₀ w₁ ≤ A₀)

def Judgement (C D : Panel.Family N n)
    (d : ℕ+) (w₁ μ κ B₀ A₀ : ℝ) :=
  |corr C π₁ D| ≤ A₀/2 ∧ ∀ H₀, A₀ ≤ H₀ → coefficient d * H₀ ≤ 1 →
    ∀ (v : AngleSlot M → ℝ), ‖v‖ ≤ b → J (expPoint t v) ≠ 0 ∧
    ‖jointRatio C π₁ D v - main (corr C π₁ D)‖ ≤
      exchangeError (n+n) (d.val*(4*(n+n))) i d s δ w₁ β₀ β μ κ B₀ b H₀ +
        3/2 * (H₀*(i*PairSum.rowFee s δ β₀ w₁))

include wt ordinary aa ab a g po hb mu lrg multi b₀ geo rp tol in
theorem delivery (out : Panel.Output (C.combine D) π₁ (Panel.repeatCode d _) w₁) :
    Judgement π₁ C D d w₁ μ κ B₀ A₀ := by
  obtain ⟨Q₁,s₁⟩ := aa
  obtain ⟨Q₂,s₂⟩ := ab
  let u := Panel.repeatCode d (n+n)
  obtain ⟨V,T,K₁,X,f,_⟩ := out
  obtain ⟨P,y⟩ := PairSum.extract (C.combine D) π₁ u a g f.2.1
  have live : Realized (C.combine D) π₁ P := ⟨_,y.1⟩
  have t₀ := lt_of_lt_of_le (gain_pos s δ) a.active
  have l₀ := row_nn s a.cut (β₀:=β₀) (by rw [← π₁.scales]; positivity) g
  have leak := Chain.coupon (C.combine D) π₁ w l₀ geo y.1
  rw [leakage_ofFn] at leak
  have z := y.rows (C.combine D) π₁ u
  have l := leak.trans tol
  have d₀ := corr_eq C π₁ D a.cut live
  constructor
  · rw [d₀]
    exact (ordinary_bound _ _ w wt ordinary z).trans (by gcongr)
  intro H₀ low small v tv
  have r := signal_geometric _ π₁ u a g y v tv hb w f mu lrg multi b₀ geo po rp
    (ordinary_exchange _ _ u w wt ordinary P) (tol.trans low) small
  rw [ordinary_id _ _ ordinary,split_rate C π₁ D s₁ s₂ live a.cut w wt,
    Real.exp_add,Complex.ofReal_mul] at r
  rw [d₀]
  refine ⟨r.1,(ordinary_price C D u w wt ordinary l₀ z r.2).trans (add_le_add
    (enlarge_angle g tv _ _ _ _) ?_)⟩
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (l.trans low) (by positivity)) (by norm_num)

#print axioms Judgement
#print axioms delivery
end Signal
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

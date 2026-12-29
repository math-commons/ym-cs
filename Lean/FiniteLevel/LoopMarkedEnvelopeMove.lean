import LoopMarkedMultiplicity
/-!
# Scale-independent scalar budget for all marked steps of a single contour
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
variable {σ : ℝ} (hσ : 0 ≤ σ)
    (q : Fin n → Site (fine l M))
    (o : Site (fine l M))
variable {N : Shape} {w₁ y : ℝ}
    {T : Series (Var (fine l M) n)}
    {C : Fin n → Chart (fine l M) t b}
    (a c : Fin n → Color)
variable {u : Fin n → Axis} {B ρ : ℝ}

def gain (s : Scale l m H) (δ : ℝ) := 1 + 4*price2 s δ

lemma gain_pos (s : Scale l m H) (δ : ℝ) : 0 < gain s δ :=
  add_pos_of_pos_of_nonneg one_pos (mul_nonneg (by norm_num)
    (mul_nonneg (tariff_nn s) (sq_nonneg _)))

structure Envelope (s : Scale l m H) (σ B w₁ : ℝ) : Prop where
  lrg : 2 ≤ l.val
  slow : 24*σ ≤ l.val
  rate : σ ≤ rateOut s
  enabled : 0 < σ
  count : 0 ≤ B
  size : 0 ≤ w₁
  reserve : 2*(tariff s*w₁) ≤ 1
  space : 3*B*w₁ * siteFee l σ ≤ quota s/8

theorem Envelope.next (h : Envelope s σ B w₁) :
    Envelope s σ (l.val*B) (w₁/l.val) := by
  refine ⟨h.lrg,h.slow,h.rate,h.enabled,mul_nonneg (by positivity) h.count,
    div_nonneg h.size (by positivity),?_,?_⟩
  · have a := div_le_self h.size (show (1:ℝ) ≤ l.val by exact_mod_cast l.pos)
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left a (tariff_nn s))
      zero_le_two).trans h.reserve
  rw [show 3*((l.val:ℝ)*B)*(w₁/l.val) = 3*B*w₁ by field_simp]
  exact h.space

theorem Envelope.fund (h : Envelope s σ B w₁) (ht : 0 < ε)
    (d : Quarter hσ D) (test : MatrixPrice l hσ q C w₁)
    (multi : Multiplicity q u B) (paid : gain s δ * ε^2 ≤ 1) (cap : 8*ε ≤ δ) :
    Funded s δ ε (gain s δ*ε^2) (gain s δ) hσ q C D w₁ := by
  have p := gain_pos s δ
  refine ⟨d,test,h.rate,h.slow,h.lrg,h.size,h.reserve,?_,by positivity,paid,?_,le_rfl,p.le,cap⟩
  · exact fun x => (crowd_bound q h.enabled (mul_nonneg (mul_nonneg (by norm_num)
      h.count) h.size) (fun o => mul_le_mul_of_nonneg_right (multi.site o) h.size) x).trans h.space
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (sq_nonneg _)

#print axioms gain_pos
#print axioms Envelope.next
#print axioms Envelope.fund
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot


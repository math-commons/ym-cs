import LoopMarkedTracePlan
/-!
# Uniform geometry, exact pressure and cutoff tests at every prefix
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
open ScoreRows.Propagation.Assembly
open YMCS.Marked.XJ.Match.Compatible.LocalLift (SingleChart)
open LatticePaths
open YMCS.AbsoluteComposition YMCS.Occurrence YMCS.AbsoluteSeries
open Stable
variable {l : ℕ+} {M N : Shape} {β₀ β τ t b ε δ ξ Z μ₁ H₁ : ℝ}
    {m H R K : ℝ} {s₀ s : Scale l m H}
    {σ : ℝ} {hσ : 0 ≤ σ} {k : ℤ}
    {A : Field (fine l M) → ℝ} {B : Branch l M β τ A}
    {i : ℕ} {G : Dens (fine l M)} {E : Branch l M β τ (candidate i t β A G)}
    {J : Field M → ℂ} {U : (Field N → ℂ) → Field M → ℂ}
    {w₁ B₀ : ℝ}
    (C : Contour N)
    (π₁ : Plan s₀ s R K t b τ δ ξ Z μ₁ H₁ hσ N β₀ k i M β J U)

theorem Envelope.over (e : Envelope s σ B₀ w₁) (i : ℕ) :
    Envelope s σ (enlarged l B₀ i) (reduced l w₁ i) := by
  induction i with
  | zero => simpa [enlarged,reduced] using e
  | succ i ih =>
    simpa only [enlarged,reduced,pow_succ',mul_assoc,div_div_eq_mul_div,
      div_div_eq_mul_div,div_div, mul_comm (l.val:ℝ)] using ih.next

variable {u : Fin C.word.length → Axis}

include π₁ in
theorem Plan.count (h : Multiplicity (ColourPath.bases C) u B₀) :
    Multiplicity (π₁.locations C) u (enlarged l B₀ i) := by
  induction π₁ with
  | start => simpa [enlarged,locations,sites] using h
  | next _ _ _ _ _ _ ih =>
    rw [enlarged,pow_succ',mul_assoc]
    exact ih.round

structure Ready (s : Scale l m H) (δ β : ℝ) : Prop where
  cut : 0 < δ
  active : gain s δ ≤ β
  passes : 64 ≤ δ^2*β

lemma Ready.prev (h : Ready s δ (β/l.val)) : Ready s δ β := by
  have b := lt_of_lt_of_le (gain_pos s δ) h.active
  have p : 0 < β := (div_pos_iff_of_pos_right (by positivity : (0:ℝ) < l.val)).mp b
  have a := div_le_self p.le (show (1:ℝ) ≤ l.val by exact_mod_cast l.pos)
  exact ⟨h.cut,h.active.trans a,h.passes.trans (mul_le_mul_of_nonneg_left a (sq_nonneg _))⟩

lemma Ready.pay (h : Ready s δ (β/l.val)) (sq : β*ε^2 = l.val) :
    gain s δ * ε^2 ≤ 1 ∧ 8*ε ≤ δ := by
  have e : (β/l.val)*ε^2 = 1 := by rw [div_mul_eq_mul_div,sq,div_self (by positivity)]
  refine ⟨(mul_le_mul_of_nonneg_right h.active (sq_nonneg ε)).trans e.le,?_⟩
  have i := mul_le_mul_of_nonneg_right h.passes (sq_nonneg ε)
  rw [mul_assoc,e,mul_one] at i
  nlinarith [h.cut]

def fixed (s : Scale l m H) (δ β₀ w₁ : ℝ) := gain s δ * ((l.val:ℝ)/β₀) * w₁

include π₁ in
theorem Plan.normal (h : 0 < β) (sq : β*ε^2 = l.val) :
    pressure s δ ε (reduced l w₁ i) = fixed s δ β₀ w₁ := by
  rw [fixed,pressure,reduced,← π₁.scales,← show β*ε^2 = (l.val:ℝ) from sq]
  field_simp

#print axioms Envelope.over
#print axioms Plan.count
#print axioms Ready.prev
#print axioms Ready.pay
#print axioms Plan.normal
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

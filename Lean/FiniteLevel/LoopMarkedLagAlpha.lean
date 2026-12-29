import LoopMarkedLagPair
/-!
# Uniform lag coordinates at one resolution including the first mesh interval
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
    {n : ℕ} (C : Panel.Family N n)
    (π₁ : Plan s₀ s R K t b τ δ ξ Z μ₁ H₁ hσ N β₀ k i M β J U)


namespace PairSum
open Panel
open Ink (slot)
variable {r : ℕ} {d : ℕ+} (e : Fin r ≃ Fin (4*n) × Fin d.val)

variable {S j : ℕ}
    (s₁ : 0 < σ) (p : 2 ≤ l.val)
    (h : (l.val:ℝ)^i ≤ S)
    (x : j < S)

def fraction (σ : ℝ) := min 1 σ / 2

def baselineLag (σ : ℝ) := 3+6*σ - 2*Real.log (fraction σ)

def zoom (S j : ℕ) := (S:ℝ) / (j+1)

def zone (σ : ℝ) (S j : ℕ) := baselineLag σ + 2*Real.log (zoom S j)

include s₁ in
lemma fraction_pos : 0 < fraction σ := by unfold fraction; positivity

lemma fraction_lt (σ : ℝ) : fraction σ < 1 := by
  rw [fraction]
  linarith only [min_le_left (1:ℝ) σ]

include x in
lemma zoom_one : 1 ≤ zoom S j := by
  rw [zoom,le_div_iff₀ (by positivity),one_mul]
  exact_mod_cast x

include x s₁ in
lemma zoom_coupon :
    coupon (creditAt σ (fraction σ / zoom S j)) = zone σ S j := by
  have z := zoom_one x
  have q := fraction_pos s₁
  have a := zero_lt_one.trans_le z
  rw [coupon_small s₁.le ((div_le_self q.le z).trans_lt (fraction_lt _)) (div_pos q a),
    Real.log_div q.ne' a.ne',zone,baselineLag]
  ring

include h p s₁ in
lemma contact_coupon : coupon (-(i:ℝ)) ≤ zone σ S 0 := by
  have u := fraction_pos s₁
  have k := Real.log_nonpos u.le (fraction_lt _).le
  have e := Real.log_le_log (by positivity) h
  rw [Real.log_pow] at e
  have a := mul_le_mul_of_nonneg_left (half_log p) (Nat.cast_nonneg (α:=ℝ) i)
  rw [zone,baselineLag,coupon]
  simp only [zoom,Nat.cast_zero,zero_add,div_one]
  split
  · linarith
  next y =>
    have g : (i:ℝ) = 0 := by linarith [(Nat.cast_nonneg (α:=ℝ) i)]
    rw [g,neg_zero,neg_zero,Real.exp_zero]
    linarith

#print axioms fraction_pos
#print axioms zoom_one
#print axioms zoom_coupon
#print axioms contact_coupon
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot


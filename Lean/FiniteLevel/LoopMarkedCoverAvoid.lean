import LoopMarkedCoverReach
/-!
# From a single pair separation inequality to the whole hierarchy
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

variable (w : ∀ j k : Fin n, Choice C.rule j k) {μ κ α a : ℝ}
    (p : 2 ≤ l.val) (v : 0 < μ)
    {J' : Field (fine l M) → ℂ} {U' : (Field N → ℂ) → Field (fine l M) → ℂ}
    (old : Plan s₀ s R K t b τ δ ξ Z μ₁ H₁ hσ N β₀ k i (fine l M) β J' U')

def Avoid (l : ℕ+) (i : ℕ) (σ a : ℝ) :=
  ∀ j k, ¬ (w j k).claimed → ∀ m : ℕ,
    a + 6*σ + m ≤ (l.val:ℝ)^m * (σ*gap (C.origin j) (C.origin k) / (l.val:ℝ)^i)

lemma Avoid.previous (h : Avoid C w l (i+1) σ a) : Avoid C w l i σ (a+1) := by
  intro j k t m
  have s := h j k t (m+1)
  rw [pow_succ,pow_succ,Nat.cast_add,Nat.cast_one] at s
  rw [show ∀ x y z : ℝ, x * l.val * (y/(z*l.val)) = x*(y/z) by
    intro x y z
    rw [div_mul_eq_div_div]
    field_simp] at s
  linarith only [s]

include p in
lemma Avoid.step (h : Avoid C w l (i+1) σ a) :
    Far C.rule w (Panel.sites C old) σ a := by
  intro j k y
  have b := mul_le_mul_of_nonneg_left (abs_le.mp (prefix_gap C old p j k)).1 hσ
  have z₀ := h j k y 0
  rw [Nat.cast_zero,add_zero,pow_zero,one_mul,mul_div_assoc] at z₀
  linarith only [z₀,b]

include p v in
theorem along (h : Reach C w σ μ κ) (g : Avoid C w l i σ a) :
    Geometry C w μ (offset κ μ σ) π₁ a := by
  induction π₁ generalizing a with
  | start => trivial
  | @next j M β ε A G B E J U W past he sq y move read ih =>
    exact ⟨ih (Avoid.previous C w g),Reach.spread C w p v past h,Avoid.step C w p past g⟩

#print axioms Avoid.previous
#print axioms Avoid.step
#print axioms along
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot


import LoopMarkedCoverGeometry
/-!
# The actual weighted Gram row controls every containing-set price on its grid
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

variable (w : ∀ j k : Fin n, Choice C.rule j k)
    {μ κ a₀ : ℝ} {ub : Fin n → Axis}
    (mu : 0 < μ) (lrg : 2 ≤ l.val)
    (multi : Multiplicity C.origin ub B₀) (b₀ : 0 ≤ B₀)
    (y₀ : 0 ≤ rowFee s δ β₀ w₁)

def unitBound (l : ℕ+) (μ κ B₀ : ℝ) (L : ℝ) (i : ℕ) :=
  constant l μ κ B₀ * (l.val:ℝ)^i * L

lemma doubles {L : ℝ} (g : 0 ≤ L) (a : 2 ≤ l.val) (h : 0 ≤ B₀) (i : ℕ) :
    2 * unitBound l μ κ B₀ L i ≤ unitBound l μ κ B₀ L (i+1) := by
  have v : (2:ℝ) ≤ l.val := by exact_mod_cast a
  have c := constant_nn h l μ κ
  rw [unitBound,unitBound,pow_succ]
  rw [show 2*(constant l μ κ B₀ * (l.val:ℝ)^i * L) =
    constant l μ κ B₀ * ((l.val:ℝ)^i*2)*L by ring]
  gcongr

lemma large_power (l : ℕ+) (i : ℕ) : (1:ℝ) ≤ (l.val:ℝ)^i :=
  one_le_pow₀ (by exact_mod_cast l.pos)

variable {J' : Field (fine l M) → ℂ} {U' : (Field N → ℂ) → Field (fine l M) → ℂ}
    (old : Plan s₀ s R K t b τ δ ξ Z μ₁ H₁ hσ N β₀ k i (fine l M) β J' U')
    (sp : Spread C.rule w (Panel.sites C old) σ μ κ) {A' : MatrixAt n}
    (y : Row σ (Panel.sites C old) A' (rowFee s δ β₀ w₁))

include mu multi b₀ y₀ sp y in
lemma one_step (x : Fin n) :
    |A' x x| + halo C.rule w x A' ≤ unitBound l μ κ B₀ (rowFee s δ β₀ w₁) i := by
  have t := Panel.count C old multi
  have m := cover_bound C.rule w (Panel.sites C old) A' x y mu t
    (show 0 ≤ enlarged l B₀ i by unfold enlarged; positivity) sp y₀
  have b := (single_le_sum (f:=fun j => |A' x j|) (fun j _ => abs_nonneg _) (mem_univ x)).trans
    (y.plain hσ x)
  have r := le_mul_of_one_le_left y₀ (large_power l i)
  have c := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (le_abs_self (siteFee l μ))
      (show 0 ≤ 3*enlarged l B₀ i by unfold enlarged; positivity))
    (Real.exp_pos κ).le) y₀
  refine (add_le_add (b.trans r) (m.trans c)).trans ?_
  unfold unitBound constant enlarged
  apply le_of_eq
  ring

#print axioms doubles
#print axioms large_power
#print axioms one_step
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot


import LoopMarkedJetScalar
/-!
# The incident singleton after adding inherited activity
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
open LatticePaths
variable {F : Fin n → Series (Var (fine l M) n)}
    {ψ : Fin n → Field (fine l M) → ℂ} (rep : Represents t b F ψ)
    {α : Fin n → ℂ} (ha : disk α)
variable (q₀ : Fin n → Point (fine l M) 1)
    {σ y : ℝ} (hσ : 0 ≤ σ)
    (anchor : Fin n → Site (fine l M)) {j : ℕ}
    (H₁ : Fin j → Series (Var (fine l M) n)) {Z : Series (Var M n)}
    (hn : Near (outSite q₀) (includeLow _ _) hσ (inSite q₀) (tagged L (Fin n))
      F (labels _) (labels _) anchor H₁ y s E t b ε δ O Z)
variable {s₀ : Scale l m H}
  {R K : ℝ} {A₀ : Field (fine l M) → ℝ} {E₀ : Branch l M β τ A₀}
  {W₀ : Comparison.Window l M} (mv : Move s₀ s R K t b ε δ E₀ E W₀)
  (d v : Leg (fine l M)) (i j : Fin n) (a c g z : Color)
def solo (W : CoreForm E t 0) (d : Leg (fine l M)) (ε : ℝ) (a c : Color) :=
  if a = c then -(((ε^2)*(3*pairing (d.row W) (d.row W)) : ℝ) : ℂ) / 2 else 0

lemma solo_factor : (if a = c then d.traceLead W ε δ else 0) =
    (factor (δ/ε) : ℂ) * solo W d ε a c := by
  rw [solo]
  split
  · rw [Leg.traceLead]
    push_cast
    ring
  rw [mul_zero]

include src row hb W rep hn in
theorem root_error (i : Fin n) :
    ‖entry (degree M i) Z - single (root L F) s ε δ (point M 1) O i‖ ≤
      inheritedPrice hσ (inSite q₀) F (labels _) anchor H₁ y s ε δ i :=
  choose_none _ _ _ _ _ (aggregate src row hb W rep q₀ hσ anchor H₁ hn i)

variable {Z₀ : Series (Var M n)}
    (whole₀ : Whole (includeLow _ _) (tagged L (Fin n)) (∑ j, F j)
      s E t b ε δ G Z₀)
    (hn₀ : Near (outSite q₀) (includeLow _ _) hσ (inSite q₀) (tagged L (Fin n))
      F (labels _) (labels _) anchor H₁ 0 s E t b ε δ O Z₀)
    (adm : Slice.Admitted G)

include src row hb W rep hn mv whole₀ hn₀ adm in
theorem clipped_solo (h : ψ i = d.element a c) :
    ‖entry (degree M i) Z - (factor (δ/ε) : ℂ) * solo W d ε a c‖ ≤
      inheritedPrice hσ (inSite q₀) F (labels _) anchor H₁ y s ε δ i +
      (rootPrice4 hσ (inSite q₀) F (labels _) anchor s ε δ i +
       fee s δ * (d.price (rawRadius s δ))^2 * ε^4) := by
  have g := root_error src row hb W rep q₀ hσ anchor H₁ hn i
  have k := root_error src row hb W rep q₀ hσ anchor H₁ hn₀ i
  simp only [inheritedPrice,mul_zero,zero_mul,add_zero] at k
  rw [← solo_factor]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add g ?_)
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add ?_
    (scalar_error src row hb W rep q₀ whole₀ mv d i a c adm h))
  exact (norm_sub_rev _ _).trans_le k

#print axioms solo_factor
#print axioms root_error
#print axioms clipped_solo

variable {price : Fin n → ℝ}
    (hi : Incident (outSite q₀) hσ (labels M) anchor Z price)

include src row hb W rep hn mv whole₀ hn₀ adm hi in
theorem solo_error (h : ψ i = d.element a c) (g : 8 * ε ≤ δ) :
    ‖entry (degree M i) Z - solo W d ε a c‖ ≤
      2 * (inheritedPrice hσ (inSite q₀) F (labels _) anchor H₁ y s ε δ i +
      (rootPrice4 hσ (inSite q₀) F (labels _) anchor s ε δ i +
       fee s δ * (d.price (rawRadius s δ))^2 * ε^4) +
      64/(3*δ^2) * ε^2 * price i) := by
  obtain ⟨u,v,_⟩ := physical_disc src.source
  have m₁ := choose_none _ _ _ _ _ (absolute_row M i _ Z _ (hi i))
  have m₂ := clipped_solo src row hb W rep q₀ hσ anchor H₁ hn mv d i a c whole₀ hn₀ adm h
  have p := unclip_sum (univ : Finset Unit) (fun _ => 1) (fun _ => zero_le_one)
    (fun _ => entry (degree M i) Z) (fun _ => solo W d ε a c)
    (inheritedPrice hσ (inSite q₀) F (labels _) anchor H₁ y s ε δ i +
       (rootPrice4 hσ (inSite q₀) F (labels _) anchor s ε δ i +
       fee s δ * (d.price (rawRadius s δ))^2 * ε^4)) (price i) _ _ (enough_variance src g) (covariance_loss (radius_positive src) ε δ u v rfl)
  simp only [Fintype.sum_unique,one_mul] at p
  exact p m₁ m₂

#print axioms solo_error
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

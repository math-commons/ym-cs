import LoopMarkedJetBlock
/-!
# Signed incident residual with the exact singleton and two-body block removed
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
variable {F : Fin n → Series (Var (fine l M) n)}
    {ψ : Fin n → Field (fine l M) → ℂ} (rep : Represents t b F ψ)
    {α : Fin n → ℂ} (ha : disk α)
variable (q₀ : Fin n → Point (fine l M) 1)
    {σ y : ℝ} (hσ : 0 ≤ σ)
    (anchor : Fin n → Site (fine l M)) {j : ℕ}
    (H₁ : Fin j → Series (Var (fine l M) n)) {Z : Series (Var M n)}
    (hn : Near (outSite q₀) (includeLow _ _) hσ (inSite q₀) (tagged L (Fin n))
      F (labels _) (labels _) anchor H₁ y s E t b ε δ O Z)
lemma retain_cut_sub (B : Set J) (Y Z : Series J) (R : (J →₀ ℕ) → Prop) :
    retain R (cut B Z - cut B Y) = retain (fun m => R m ∧ misses B m) (Z - Y) := by
  apply YMCS.Degrees.same
  intro m
  have f (U V : Series J) : entry m (U - V) = entry m U - entry m V :=
    map_sub (projection m) U V
  simp only [retain_entry,f,cut]
  by_cases g : R m <;> by_cases k : misses B m <;> simp [g,k]

include src row W hb rep hn in
theorem residual (i : Fin n) (R : (Var M n →₀ ℕ) → Prop) :
    cost (outgoing (outSite q₀) hσ (anchor i))
      (retain R (cut (angular M n) (touch (labels M i) Z) -
        block M (single (root L F) s ε δ (point M 1) O)
          (coupling (root L F) s ε δ (point M 1)) i)) ≤
      inheritedPrice hσ (inSite q₀) F (labels _) anchor H₁ y s ε δ i := by
  obtain ⟨Y,r,k⟩ := hn i
  have u : cut (angular M n) Y =
      block M (single (root L F) s ε δ (point M 1) O)
        (coupling (root L F) s ε δ (point M 1)) i := by
    apply from_disk
    intro z hz
    let g : Here E (includeLow (AngleSlot M) (Fin n)) t b :=
      ⟨point M z, point_disk M hz, 0, by simpa using hb.le, by intro; simp [point,includeLow], W⟩
    exact (r g).trans (actual_jet src row hb W rep hz q₀ i)
  rw [← u,retain_cut_sub]
  exact k _

#print axioms retain_cut_sub
#print axioms residual
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

import LoopMarkedBundleRead
/-!
# The whole inherited series evolves by the signed normalized physical fiber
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
open scoped YMCS.AbsoluteSeries
open ScoreRows.Propagation ScoreRows.Propagation.Assembly Conversion
variable {R K T : Series (Var (fine l M) n)} {Z Y : Series (Var M n)}
    (C : Fin n → Chart (fine l M) t b) (a c : Fin n → Color)

def Push (s : Scale l m H) (E : Vacuum.Branch l M β τ A) (t b ε δ : ℝ)
    (G : Field (fine l M) → ℂ) (L : JointLift l M) (T : Series (Var (fine l M) n))
    (Y : Series (Var M n)) : Prop :=
  ∀ v : AngleSlot M → ℝ, ‖v‖ ≤ b → ∀ B : CoreForm E t v,
    partition (δ/ε) (signedPacket B G ε (δ/ε)) ≠ 0 ∧
    Integrable (fun X => weigh (chartLaw v B G ε δ X)
      (seriesAt T (angleAt L v s ε X))) (cubeLaw l M ε δ) ∧
    seriesAt Y (rc v) = ∫ X, weigh (chartLaw v B G ε δ X)
      (seriesAt T (angleAt L v s ε X)) ∂cubeLaw l M ε δ

include src row in
theorem push_static (w : Whole (includeLow _ _) (tagged L (Fin n)) T s E t b ε δ G Z) :
    Push s E t b ε δ G L T (Z + subst T (static n D)) := by
  intro v hv B
  refine ⟨(w.2 (current v B L 0 (by intro; simp) row.reads hv)).1,
    packed_integrable L T Z v B row.reads hv w (radius_positive src),?_⟩
  rw [static_fiber src row v hv B,packed_eq L T Z v B row.reads hv w (radius_positive src)]

include src row hb in
theorem push_bundle (stage : Stage M (fine l M) t b D)
    (k : Bare K) (w : Whole (includeLow _ _) (tagged L (Fin n))
      (live C a c R) s E t b ε δ G Z) :
    Push s E t b ε δ G L (bundle C a c R K)
      (bundle (stage.pull ∘ C) a c (carry D R Z) (credit D K Z)) := by
  rw [bundle_next hb stage]
  exact push_static src row (whole_credit src row k w)

theorem Push.linear (g : Push s E t b ε δ G L T Y) (F : Series (Fin n) →L[ℝ] ℂ)
    (f : Respects F) {v : AngleSlot M → ℝ} (hv : ‖v‖ ≤ b) (B : CoreForm E t v) :
    F (seriesAt Y (rc v)) = ∫ X, chartLaw v B G ε δ X *
      F (seriesAt T (angleAt L v s ε X)) ∂cubeLaw l M ε δ := by
  obtain ⟨_,u,r⟩ := g v hv B
  rw [r,← F.integral_comp_comm u]
  simp_rw [show ∀ z S, F (weigh z S) = z * F S from f]

#print axioms push_static
#print axioms push_bundle
#print axioms Push.linear
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot


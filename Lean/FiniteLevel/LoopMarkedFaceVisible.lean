import LoopMarkedFaceFlow

/-!
# A single Hessian upper bound tests all plaquettes in the same signed fiber
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Metric
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball
open YMCS.Triple YMCS.Torus.Vacuum
variable {r : ℝ} (hr : 0 < r)
variable {ι : Type} [Fintype ι]
open Cells Slice Slice.Continuation Comparison
open YMCS.MeanSeries YMCS.Ward.Path
variable {l : ℕ+} {M : Shape} {β τ t b ε δ : ℝ} {A : Field (fine l M) → ℝ}
    {E : Branch l M β τ A}
variable {m H m₀ H₀ R K : ℝ} {s₀ s : Scale l m₀ H₀}
    {A₀ : Field (fine l M) → ℝ} {E₀ : Branch l M β τ A₀} {W₀ : Comparison.Window l M}
    (mv : Move s₀ s R K t b ε δ E₀ E W₀)
variable {G : Field (fine l M) → ℂ} (adm : Slice.Admitted G)
open Prediction

open LatticePaths
variable (W : CoreForm E t 0)
open ScoreRows.Propagation.Assembly.Moving
open YMCS.AbsoluteComposition YMCS.Occurrence YMCS.Marked.Analytic
variable {L : JointLift l M} (src : ExactSource s E t b ε δ G)
    (hrd : ReadsLift s E t b ε δ L) (hb : 0 < b)
    {C : Contour (fine l M)} {F : Series (AngleSlot (fine l M))}
    (f : FieldSeries t b C.value F)
open YMCS.AbsoluteSeries YMCS.SpatialCost YMCS.Evaluation
variable {n : ℕ} (P : Fin n → TwoFields.Mixed l M (AngleSlot M))
    (O : First l M)
variable {σ : ℝ} (hσ : 0 ≤ σ) (rt : σ ≤ rateOut s)
    (q : Fin n → Site (fine l M)) (o : Site (fine l M))
    (ok : ∀ i, incident (TwoFields.corners l M) P q hσ i ≤ quota s / 2)
variable (same : s.r = s₀.r)
variable {U : TwoFields.Mixed l M (AngleSlot M)} {φ J : Modes l M → ℂ}
variable {ψ : Field (fine l M) → ℂ}
variable {N : Shape}


include mv

theorem control_at_origin :
    0 < t ∧ ∃ m₁ H₁, 0 < H₁ ∧ ∀ K₁ : CoreForm E t 0, Controls m₁ H₁ K₁ := by
  obtain ⟨_,_,m₁,H₁,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,core,gate,cover,_⟩ := mv.data
  have h := cover.2.2 (u:=(0:AngleSlot M → ℝ)) (by simpa using cover.1)
  obtain ⟨V,k⟩ := (core.kinetic.matched.2.2.1 _ h).2
  refine ⟨gate.pos,m₁,|H₁|+1,by positivity,?_⟩
  intro Y
  rw [form_unique Y V]
  intro v
  exact ⟨(k v).1,(k v).2.trans (mul_le_mul_of_nonneg_right
    (by linarith [le_abs_self H₁]) (sq_nonneg _))⟩

variable (C : Contour (fine l M))
include W src hb same

theorem flow_visible (i : Free l M) (h : Controls m H W)
    (on : flow i C.point C.word ≠ 0)
    (room : visiblePrice s C C t δ ε * H^2 < 3/2) :
    let U := signedPacket W G ε (δ/ε)
    partition (δ/ε) U ≠ 0 ∧ 0 < (covarianceAt W C C ε (δ/ε) U).re := by
  have a := flow_floor mv W i C h on
  have q := pow_le_pow_left₀ zero_le_one a 2
  rw [one_pow,mul_pow] at q
  apply visible mv W src hb same C C (control_at_origin mv).1.le
  apply lt_of_mul_lt_mul_right _ (sq_nonneg H)
  change _ < 3/2 * (varianceOf W C)^2 * H^2
  linarith only [room,q]

theorem face_visible (x : Site (fine l M)) (a j : Axis) (ne : a ≠ j)
    (ha : 1 < (fine l M a).val) (hj : 1 < (fine l M j).val)
    (h : Controls m H W)
    (room : visiblePrice s (plaquette x a j) (plaquette x a j) t δ ε * H^2 < 3/2) :
    let U := signedPacket W G ε (δ/ε)
    let F := plaquette x a j
    partition (δ/ε) U ≠ 0 ∧ 0 < (covarianceAt W F F ε (δ/ε) U).re := by
  obtain ⟨i,u⟩ := face_flow x a j ne ha hj
  exact flow_visible mv W src hb same _ i h u room

#print axioms control_at_origin
#print axioms flow_visible
#print axioms face_visible
end YMCS.Torus.WilsonLoop.Marked.Ball

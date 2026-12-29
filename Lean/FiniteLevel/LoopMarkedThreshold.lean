import LoopMarkedFaceVisible

/-!
# A volume-independent positivity threshold at fixed angle and Hessian scales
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
variable {m H m₀ H₀ R K : ℝ} {s₀ s : Scale l m H}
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


variable {d₁ d₂ : ℝ}

def Room (s : Scale l m H) (δ t d₂ ε : ℝ) (n : ℕ) :=
  (Real.exp (2*t*n)-1)^4 * fullBill s δ ε * ε^2 * d₂^2 < 3/2

theorem small_room (s : Scale l m H) (δ t d₂ : ℝ) (n : ℕ) :
    ∀ᶠ ε : ℝ in 𝓝 0, Room s δ t d₂ ε n := by
  let f := fun ε : ℝ => (Real.exp (2*t*n)-1)^4 * fullBill s δ ε * ε^2 * d₂^2
  have c : Continuous f := by unfold f fullBill crossBill; fun_prop
  have e : f 0 < 3/2 := by simp [f]
  exact (c.tendsto 0).eventually (gt_mem_nhds e)

lemma room_for (C : Contour (fine l M)) (room : Room s δ t d₂ ε C.word.length) :
    visiblePrice s C C t δ ε * d₂^2 < 3/2 := by
  unfold visiblePrice charge
  unfold Room at room
  exact (le_of_eq (by ring)).trans_lt room

include mv W src hb same

theorem visible_face (x : Site (fine l M)) (a j : Axis) (ne : a ≠ j)
    (ha : 1 < (fine l M a).val) (hj : 1 < (fine l M j).val)
    (h : Controls d₁ d₂ W) (room : Room s δ t d₂ ε 4) :
    let U := signedPacket W G ε (δ/ε)
    let F := plaquette x a j
    partition (δ/ε) U ≠ 0 ∧ 0 < (covarianceAt W F F ε (δ/ε) U).re :=
  face_visible mv W src hb same x a j ne ha hj h (room_for _ room)

theorem visible_all_faces :
    ∃ m₁ H₁, 0 < H₁ ∧ Controls m₁ H₁ W ∧
      ∀ (x : Site (fine l M)) (a j : Axis), a ≠ j →
      1 < (fine l M a).val → 1 < (fine l M j).val →
      let U := signedPacket W G ε (δ/ε)
      let F := plaquette x a j
      1 ≤ varianceOf W F * H₁ ∧ partition (δ/ε) U ≠ 0 ∧
      (Room s δ t H₁ ε 4 → 0 < (covarianceAt W F F ε (δ/ε) U).re) := by
  obtain ⟨p,d₁,d₂,e,h⟩ := control_at_origin mv
  refine ⟨d₁,d₂,e,h W,fun x a j n u v => ?_⟩
  exact ⟨face_floor mv W x a j n u v (h W),
    (connected_price mv W src hb same (plaquette x a j) (plaquette x a j) p.le).1,
    fun room => (visible_face mv W src hb same x a j n u v (h W) room).2⟩

#print axioms small_room
#print axioms room_for
#print axioms visible_face
#print axioms visible_all_faces
end YMCS.Torus.WilsonLoop.Marked.Ball

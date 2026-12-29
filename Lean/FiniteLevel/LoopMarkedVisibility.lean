import LoopMarkedConnectedPrice

/-!
# A quantitative visibility test for nonzero signed connected fluctuations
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


def visiblePrice (s : Scale l m H) (C D : Contour (fine l M)) (t δ ε : ℝ) :=
  charge t C * charge t D * fullBill s δ ε * ε^2

variable (C D : Contour (fine l M))
include mv W src hb same

theorem scaled_connected (ht : 0 ≤ t) :
    let U := signedPacket W G ε (δ/ε)
    ‖covarianceAt W C D ε (δ/ε) U / (ε:ℂ)^4 - (leading W C D : ℂ)‖ ≤
      visiblePrice s C D t δ ε := by
  have h := (connected_price mv W src hb same C D ht).2
  have a := (physical_disc src).1
  have ez : (ε:ℂ)^4 ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr a.ne')
  dsimp only
  rw [div_sub' ez,norm_div,norm_pow,Complex.norm_real,Real.norm_of_nonneg a.le]
  push_cast at h
  rw [div_le_iff₀ (by positivity)]
  exact h.trans (le_of_eq (by unfold visiblePrice; ring))

theorem visible (ht : 0 ≤ t)
    (sep : visiblePrice s C D t δ ε < leading W C D) :
    let U := signedPacket W G ε (δ/ε)
    partition (δ/ε) U ≠ 0 ∧ 0 < (covarianceAt W C D ε (δ/ε) U).re := by
  have v := scaled_connected mv W src hb same C D ht
  have r := lt_of_le_of_lt ((Complex.abs_re_le_norm _).trans v) sep
  have a := (physical_disc src).1
  rw [Complex.sub_re,Complex.ofReal_re,← Complex.ofReal_pow,Complex.div_ofReal_re] at r
  have h := (abs_lt.mp r).1
  refine ⟨(connected_price mv W src hb same C D ht).1,?_⟩
  apply (div_pos_iff_of_pos_right (by positivity : 0 < ε^4)).mp
  linarith only [h]

#print axioms scaled_connected
#print axioms visible
end YMCS.Torus.WilsonLoop.Marked.Ball

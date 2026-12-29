import LoopMarkedLegHistory

/-!
# Differentiating one class of marked letters preserves every other absolute price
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
variable {J : Type} {U : TwoFields.Mixed l M J} {φ ψ₀ : Modes l M → ℂ}
variable {ψ : Field (fine l M) → ℂ}
variable {N : Shape}

variable (R₀ : J → Prop) (x : J → ℂ) (hx : disk x) (Y : Series J)


def singleHit := retain (fun m => hits R₀ m = 1) Y

lemma hit_budget (u : Weight (J →₀ ℕ)) :
    cost u (singleHit R₀ Y) ≤ cost u Y := retain_price _ _ _

include hx in
lemma gate_disk {z : ℝ} (hz : |z| ≤ 1) : disk (gate R₀ z x) :=
  fun j => (gate_bound R₀ z x (by simpa using hz) j).trans (hx j)

def quotient (z : ℝ) (m : J →₀ ℕ) :=
  (z:ℂ)⁻¹ * (earn z (hits R₀ m) * (Occurrence.power x m * AbsoluteSeries.entry m Y))

include hx in
lemma quotient_control {z : ℝ} (hz : |z| ≤ 1) (m : J →₀ ℕ) :
    ‖quotient R₀ x Y z m‖ ≤ ‖AbsoluteSeries.entry m Y‖ := by
  have c := earn_bound z (by simpa using hz : ‖(z:ℂ)‖ ≤ 1) (hits R₀ m)
  have a := Evaluation.bounded (Occurrence.character x hx) m Y
  rw [quotient,← mul_assoc,norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans a
  rw [norm_mul,norm_inv]
  by_cases u : z = 0
  · simp [u]
  rw [inv_mul_le_iff₀ (norm_pos_iff.mpr (Complex.ofReal_ne_zero.mpr u)),mul_one]
  exact c

lemma quotient_limit (m : J →₀ ℕ) :
    Tendsto (fun z => quotient R₀ x Y z m) (𝓝[≠] 0)
      (𝓝 (Occurrence.power x m * AbsoluteSeries.entry m (singleHit R₀ Y))) := by
  rw [singleHit,retain_entry]
  unfold quotient earn
  cases hits R₀ m with
  | zero => simp
  | succ d =>
    have c (z : ℝ) (u : z ≠ 0) :
        (z:ℂ)⁻¹ * (((z:ℂ)^(d+1)-(0:ℂ)^(d+1)) *
          (Occurrence.power x m * AbsoluteSeries.entry m Y)) =
        (z:ℂ)^d * (Occurrence.power x m * AbsoluteSeries.entry m Y) := by
      rw [zero_pow (Nat.succ_ne_zero d),sub_zero,pow_succ',mul_assoc,
        inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr u)]
    have h : Continuous (fun z : ℝ =>
        (z:ℂ)^d * (Occurrence.power x m * AbsoluteSeries.entry m Y)) := by fun_prop
    have a := ((h.tendsto 0).mono_left nhdsWithin_le_nhds).congr'
      ((eventually_mem_nhdsWithin (s:={(0:ℝ)}ᶜ)).mono (fun z hz => (c z hz).symm))
    cases d with
    | zero => simpa using a
    | succ d => simpa using a

#print axioms hit_budget
#print axioms gate_disk
#print axioms quotient_control
#print axioms quotient_limit
end YMCS.Torus.WilsonLoop.Marked.Ball

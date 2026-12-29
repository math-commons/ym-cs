import LoopMarkedLegScalar

/-!
# Weighted one-color l1 bounds from the true rooted operator moment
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

open YMCS.HighForm.Series YMCS.RowSubstitution
variable {ρ γ L₀ : ℝ} (v : Moment (Slice.anchor l M) (HighForm.root W.symm) γ L₀)
    (a : 2*σ ≤ γ) (r₀ : 0 < ρ) (room : ρ * L₀ ≤ 1)

def signPulse (P : Map ι) (u : ι → ℝ) (i : ι) : T :=
  (if 0 ≤ scalar (rows P) i then u i else -u i) • unit 0

omit [Fintype ι] in
lemma sign_norm (P : Map ι) (u : ι → ℝ) (i : ι) : ‖signPulse P u i‖ = |u i| := by
  have z : ‖unit 0‖ = 1 := by
    have q : ‖unit 0‖^2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [unit]
    nlinarith [norm_nonneg (unit 0)]
  rw [signPulse,norm_smul,z,mul_one,Real.norm_eq_abs]
  split <;> simp

lemma sign_exact (P : Map ι) (c : natural P) (u : ι → ℝ) :
    P (signPulse P u) 0 = ∑ i, u i * |scalar (rows P) i| := by
  have e : P (signPulse P u) 0 = ∑ i, scalar (rows P) i * signPulse P u i 0 := by
    rw [draw_of_natural P c]
    simp [draw]
  rw [e]
  apply sum_congr rfl
  intro i _
  rw [signPulse]
  split
  · rw [abs_of_nonneg (by assumption)]
    simp [unit,mul_comm]
  · rw [abs_of_neg (lt_of_not_ge (by assumption))]
    simp [unit,mul_comm]

include mv W v in
theorem weighted_pulse (i : Free l M) :
    (∑ j, Real.exp (γ * dist (Slice.anchor l M i) (Slice.anchor l M j)) *
      |scalar (rows (unscaled W i)) j|) ≤ L₀ := by
  let u := fun j => Real.exp (γ * dist (Slice.anchor l M i) (Slice.anchor l M j))
  let X := signPulse (unscaled W i) u
  have z := v i (WithLp.toLp 2 X) 1 (by
    intro j
    change ‖X j‖ ≤ u j * 1
    rw [mul_one,sign_norm,abs_of_nonneg (Real.exp_pos _).le])
  have k : ‖unscaled W i X‖ ≤ L₀ := by
    simpa [unscaled,Slice.offset] using z
  rw [← sign_exact _ (unscaled_natural mv W i)]
  exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans
    ((PiLp.norm_apply_le (unscaled W i X) 0).trans k))

#print axioms sign_norm
#print axioms sign_exact
#print axioms weighted_pulse
end YMCS.Torus.WilsonLoop.Marked.Ball

import LoopMarkedVisibility

/-!
# Lower bounds on the actual Wilson variance from a single free pulse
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


open scoped RealInnerProductSpace

lemma coordinate_energy (X : ι → T) :
    (∑ i, (X i 0)^2) ≤ ‖(WithLp.toLp 2 X : PiLp 2 (fun _ : ι => T))‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine sum_le_sum fun i _ => ?_
  change (X i 0)^2 ≤ ‖X i‖^2
  rw [EuclideanSpace.norm_sq_eq]
  simpa using (single_le_sum (s:=univ)
    (fun a _ => sq_nonneg ‖X i a‖) (mem_univ 0))

lemma pulse_norm (i : ι) :
    ‖(WithLp.toLp 2 (pulse i 0) : PiLp 2 (fun _ : ι => T))‖^2 = 1 := by
  rw [PiLp.norm_sq_eq_of_L2,sum_eq_single i]
  · change ‖pulse i 0 i‖^2 = 1
    simp [pulse,unit,EuclideanSpace.norm_sq_eq]
  · intro j _ h
    change ‖pulse i 0 j‖^2 = 0
    simp [pulse,Ne.symm h]
  simp

lemma energy_response (R : Map ι) (h : natural R) (X : ι → T) :
    (R X 0)^2 ≤ pairing R R * ‖(WithLp.toLp 2 X : PiLp 2 (fun _ : ι => T))‖^2 := by
  have e : R X 0 = ∑ i, scalar (rows R) i * X i 0 := by
    rw [draw_of_natural R h]
    simp [draw]
  rw [e]
  have a := sum_mul_sq_le_sq_mul_sq univ (scalar (rows R)) (fun i => X i 0)
  refine a.trans ?_
  have p : ∑ i, (scalar (rows R) i)^2 = pairing R R := by simp [pairing,pow_two]
  rw [p]
  exact mul_le_mul_of_nonneg_left (coordinate_energy X) (pair_nn _)

lemma excitation (i : Free l M) :
    ∃ X : Modes l M, Angular.whiten W 1 X = pulse i 0 := by
  exact (LinearMap.surjective_of_injective (Angular.whiten_inj W zero_lt_one)) _

lemma excitation_energy {i : Free l M} (X : Modes l M)
    (e : Angular.whiten W 1 X = pulse i 0) (h : Controls m H W) :
    ‖(WithLp.toLp 2 X : Space2 l M)‖^2 ≤ H := by
  have z : Slice.offset W 1 X = WithLp.toLp 2 (pulse i 0) :=
    WithLp.ofLp_injective 2 e
  have a := (h (Slice.offset W 1 X)).2
  rw [form_square,one_pow,one_mul,z,pulse_norm,mul_one] at a
  exact a

#print axioms coordinate_energy
#print axioms pulse_norm
#print axioms energy_response
#print axioms excitation
#print axioms excitation_energy
end YMCS.Torus.WilsonLoop.Marked.Ball

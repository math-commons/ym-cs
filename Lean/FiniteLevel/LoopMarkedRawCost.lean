import LoopMarkedThreshold

/-!
# A linear high-only chart gives the original displacement frame at low identity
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


variable (e : Slice.Edge l M)
open YMCS.RowSubstitution

def rawRow (W : CoreForm E t 0) (δ : ℝ) : JointLift l M :=
  fun i => ∑ j : Free l M, MeanSeries.letter (Sum.inl (j,i.2))
    ((δ * scalar (rows (edgeRow W i.1)) j : ℝ) : ℂ)

def rawRadius (s : Scale l m H) (δ : ℝ) := 2*(scaleHigh s/δ)

def rawPoint (W : CoreForm E t 0) (s : Scale l m H) (δ ε : ℝ) (X : Modes l M) :
    AngleSlot (fine l M) → ℝ :=
  fun i => δ * (ε/scaleHigh s) * edgeRow W i.1 X i.2

lemma raw_cost (d : 0 < δ) (i : AngleSlot (fine l M)) :
    ‖rawRow W δ i‖ ≤ δ * mass (edgeRow W i.1) := by
  unfold rawRow mass
  rw [mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro j _
  simp [MeanSeries.letter,norm_atom,abs_of_pos d]

include mv W hb

lemma edge_safe {X : Modes l M} (hX : X ∈ Gibbs.box (Free l M) (δ/ε)) :
    ‖ε • edgeRow W e X‖ ≤ 1 := by
  have u := (mv.returns.cut 0 (by simpa using hb.le) W).1.small X ((box_balls _).mp hX)
  rw [edgeRow]
  split
  · simp
  rename_i h
  simpa [unscaled,Slice.offset] using u ⟨e,h⟩

include src
lemma edge_mass : δ * mass (edgeRow W e) ≤ 1 := by
  obtain ⟨a,d,_⟩ := physical_disc src
  let P := edgeRow W e
  have v := edge_safe mv W hb e (line_ball P (div_pos d a).le)
  have k := saturated P (r:=δ/ε) (edge_jet mv W e).turns
  have z : ‖unit 0‖ = 1 := by
    have q : ‖unit 0‖^2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [unit]
    nlinarith [norm_nonneg (unit 0)]
  change ‖ε • P (line P (δ/ε))‖ ≤ 1 at v
  rw [k,smul_smul,← mul_assoc,mul_div_cancel₀ _ a.ne',norm_smul,z,mul_one,
    Real.norm_eq_abs] at v
  exact (le_abs_self _).trans v

theorem raw_unit :
    UnitRows (TwoFields.corners l M) le_rfl
      (locate ∘ AnalyticHistory.tail) (rawRow W δ) := by
  intro i
  simp only [mul_zero,zero_mul]
  rw [ImplicitRows.flat]
  exact (raw_cost W (physical_disc src).2.1 i).trans (edge_mass mv W src hb _)

#print axioms raw_cost
#print axioms edge_safe
#print axioms edge_mass
#print axioms raw_unit
end YMCS.Torus.WilsonLoop.Marked.Ball

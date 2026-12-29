import LoopMarkedKickRead
import LoopMarkedSees

/-!
# Original edge increments in the same low variables as the physical signed source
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

open ScoreRows ScoreRows.Propagation ScoreRows.Propagation.Assembly Conversion
variable {γ L₀ : ℝ} {hγ : 0 ≤ γ} {V : SeriesMat l M}

open YMCS.RowSubstitution
variable (disk₀ : RootDisk E t b hγ L₀ V) {ρ : ℝ} (hp : 0 < ρ)
    (room : ρ * L₀ ≤ 1) (a : 2*σ ≤ γ)
    {v : AngleSlot M → ℝ} (hv : ‖v‖ ≤ b) (B : CoreForm E t v)
    {J : Type} (p : J → Point (fine l M) 1)
variable {T₀ : Fields M} (cvt : ConversionAt Angular.test (t/2) T₀)
    (u₀ : ImplicitRows.Rows (rawMark l M) (rawMark l M) hγ 1 (front T₀))


def Convertible (t : ℝ) := ∃ j, Disk t j ∧ j*t ≤ 1

lemma eventually_convertible : ∀ᶠ t in 𝓝[>] (0:ℝ), Convertible t := by
  obtain ⟨j,_,c⟩ := Conversion.disks
  have z : Tendsto (fun t : ℝ => j*t) (𝓝[>] 0) (𝓝 0) := by
    simpa using! (continuous_const.mul continuous_id : Continuous (fun t : ℝ => j*t))
      |>.continuousWithinAt (x := 0) (s := Set.Ioi 0) |>.tendsto
  filter_upwards [c,z.eventually (ge_mem_nhds zero_lt_one)] with t u v
  exact ⟨j,u,v⟩

lemma Convertible.fronts (l : ℕ+) (M : Shape) (hγ : 0 ≤ γ) (h : Convertible t) :
    ∃ T₀ : Fields M, ConversionAt Angular.test (t/2) T₀ ∧
      ImplicitRows.Rows (rawMark l M) (rawMark l M) hγ 1 (front T₀) := by
  obtain ⟨j,d,k⟩ := h
  obtain ⟨T₁,_,r₁⟩ := (d.errors M γ hγ).1
  exact ⟨T₁,r₁,front_cost hγ k T₁ r₁ d⟩

def converted (T₀ : Fields M) (V : SeriesMat l M) (ρ : ℝ) : JointLift l M :=
  fun i => if z : Slice.marked l M i.1 then 0 else
    Moving.gaussian T₀ V ρ (⟨i.1,z⟩,i.2)

include disk₀ u₀ hp a room in
theorem converted_unit :
    UnitRows (TwoFields.corners l M) hσ
      (locate ∘ AnalyticHistory.tail) (converted T₀ V ρ) := by
  intro i
  unfold converted
  split
  · simp [zeroCost]
  rename_i k
  have f := mul_le_mul_of_nonneg_right a (by positivity : 0 ≤ (1/l.val:ℝ))
  exact (Moving.gaussian_price hγ (angleRate l hσ) f T₀ V u₀ disk₀.rows hp.le
    (⟨i.1,k⟩,i.2)).trans room

#print axioms eventually_convertible
#print axioms Convertible.fronts
#print axioms converted_unit
end YMCS.Torus.WilsonLoop.Marked.Ball

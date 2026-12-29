import DepthCube

/-! A fixed-grid uniform limit, simultaneously for all large depths,
all positive couplings and all choices of series describing the germ.
The bound on degrees ≥ 5 is the only size assumption on a reading. -/
set_option autoImplicit false
open Filter Topology Finset
open scoped ContDiff Classical
namespace YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData.RootGauge
noncomputable section
open Cells Prediction YMCS.Ward.Path Real
open YMCS.AnalyticHistory YMCS.AnalyticHistory.Powers VacuumDensity Mixed
variable {l : ℕ+} {M N : Shape} {τ r Z D t K : ℝ} {p : ℕ}
open YMCS.Variation Mixed.Susceptibility
open Continuation
open Germ YMCS.HighForm.Series YMCS.AbsoluteSeries YMCS.AbsoluteComposition
open YMCS.Evaluation YMCS.MeanSeries YMCS.Degrees YMCS.SeriesGradient
open YMCS.SpatialCost YMCS.ClassicalTail YMCS.RowSubstitution
open YMCS.Variation.Depth

def normalizedForm {p : ℕ} (t : ℝ) (T : FormAt M p) : Multi (Vars M) ℂ p :=
  (p.factorial:ℝ)⁻¹ • Complex.ofRealCLM.compContinuousMultilinearMap
    (((t^2)⁻¹*t^p) • T)

lemma normalized_continuous (t : ℝ) :
    Continuous (normalizedForm (M := M) (p := p) t) := by
  let f : FormAt M p →ₗ[ℝ] Multi (Vars M) ℂ p :=
    { toFun := normalizedForm t
      map_add' := fun x y => by
        ext1 v
        simp only [normalizedForm,smul_add,_root_.smul_apply,_root_.add_apply]
        change _ • Complex.ofRealCLM (_ + _) = _
        rw [map_add,smul_add]
        rfl
      map_smul' := fun a x => by
        ext1 v
        simp only [normalizedForm,RingHom.id_apply,_root_.smul_apply]
        rw [smul_comm ((t^2)⁻¹*t^p) a]
        change _ • Complex.ofRealCLM (a • _) = _
        rw [map_smul,smul_comm]
        rfl }
  letI := multi_finite (E := Vars M) (F := ℝ) (n := p)
  exact f.continuous_of_finiteDimensional

lemma normalized_eq (x : HistoryAt l τ M) {G : Dens M} (ht : 0 < t)
    (h : Describes t x.β x.F G) (p : ℕ) :
    coeffAt (SeriesGradient.total G) p = normalizedForm t (x.form p) := by
  ext1 v
  rw [coeffAt,_root_.smul_apply,dAt,x.scale ht h]
  rfl

def ClassicalCube (l : ℕ+) (τ t K : ℝ) (M : Shape) :=
  ∃ F : Vars M → ℂ, ∀ c, 0 ≤ c → c < 1 → ∀ ε, 0 < ε → ∃ d : ℕ,
    ∀ (x : HistoryAt l τ M), d ≤ x.n → ∀ G : Dens M, Describes t x.β x.F G →
    (∀ j, ‖tail G j‖ ≤ K) → ∀ v, ‖v‖ ≤ c → dist (F v) (SeriesGradient.total G v) < ε

theorem classical_cube (ht : 0 < t) (g : ∀ p, FormLimit l τ p) (K : ℝ) (M : Shape) :
    ClassicalCube l τ t K M := by
  choose T h using fun p => g p M
  let Q : Terms (Vars M) := fun p => normalizedForm t (T p)
  refine ⟨expansionAt Q,?_⟩
  intro c u w ε he
  by_contra bad
  push Not at bad
  choose x d G e k v m z using bad
  have a : Tendsto (fun i => (x i).n) atTop atTop := tendsto_atTop_mono d tendsto_id
  have b (p) : Tendsto (fun i => coeffAt (SeriesGradient.total (G i)) p) atTop (𝓝 (Q p)) :=
    (((normalized_continuous t).tendsto _).comp (h p x a).2).congr
      (fun i => (normalized_eq (x i) ht (e i) p).symm)
  have s := series_limit (fun i => total_rep (G i)) b 5
    (fun i _ hp => coeff_budget _ (k i) hp) u w
  obtain ⟨i,f⟩ := (Metric.tendstoUniformlyOn_iff.mp s ε he).exists
  exact (z i).not_gt (f (v i) (by simpa using m i))

end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData.RootGauge

namespace YMCS.Descent
open Torus Torus.Vacuum Torus.Vacuum.Slice
open Torus.Vacuum.Slice.ScoreRows.Propagation
open Assembly.Smoothing.MatrixData Continuation VacuumDensity.Mixed
open Susceptibility.SmoothedStep

open RootGauge

/-- Existence of a common chart and a uniform limit for all the
normalized classical readings there, with the original tail budget. -/
theorem classical_uniform {τ : ℝ} (ht : 0 < τ) :
    ∃ L : ℝ, ∀ l : ℕ+, Odd l.val → 3 ≤ l.val → L < l.val →
      ∃ t K : ℝ, 0 < t ∧ 0 ≤ K ∧ Prices l τ t K ∧ ∀ M, ClassicalCube l τ t K M := by
  obtain ⟨L,g⟩ := classical_jets ht
  refine ⟨L,?_⟩
  intro l o hl e
  obtain ⟨h,a⟩ := g l o hl e
  obtain ⟨t,K,p,k,v⟩ := prices ht h
  exact ⟨t,K,p,k,v,classical_cube p (fun n => (a n).1) K⟩

end YMCS.Descent

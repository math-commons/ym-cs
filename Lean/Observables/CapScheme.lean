import CapWindow
/-!
# The retained histories are available for the actual integer-level theories
-/
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
noncomputable section
namespace YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Marked.XJ.Match.Compatible
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
open Comparison Comparison.Window
open MeasureTheory Angular
open Forest (Profile LawIndex component)
open Propagation.Assembly.Moving.Sequence (Level Prefix Coupled Sub)
open YMCS.Ward YMCS.Vertices
open Propagation.Assembly.Moving.Sequence
open Retained
open Forest (Tall count)

open Real
variable {l : ℕ+} {τ F D V a : ℝ} {k : ℤ} {M : Shape} {n : ℕ} {p : Setup l τ k}

open Forest.Repeated

variable {N : Shape} {γ K μ σ T T₀ T₁ T₂ x y z : ℝ}
  {Q : ℕ → (ℕ → Level) → Prop}

variable {G H : Shape} {m : ℕ+} {B : ℝ} {j : ℕ}
variable {A C E b d ρ : ℝ} {u : Comparison.Budget}

variable {D' C' : ℝ} {m₀ : ℕ}

open YMCS.SignedCover.TiltDisk
variable {J : Laws M} {J' : Laws N} {s : Rect M N}



open YMCS.Torus.ObservationGrid YMCS.Torus YMCS.Depth
open ScoreRows.Propagation.Assembly.Smoothing.MatrixData.RootGauge
variable {H₀ : ℕ}


structure CapScheme (l : ℕ+) (τ : ℝ) (k : ℤ) where
  setup : Setup l τ k
  rate : ℝ
  bound : ℝ
  saving : ℝ
  positive : 0 < saving
  budget : ∃ K μ, FoldBudget l k setup.t setup.c (rateOut setup.s₂) rate bound K μ
  sectionOn : ∃ m₀, Inner setup m₀
  returns : ∀ n, ∃ V : ℝ, 0 < V ∧ ReturnsWords setup rate bound saving n V

open YMCS.Descent in
theorem actual_caps (ht : 0 < τ) :
    ∃ L : ℝ, ∀ l : ℕ+, Odd l.val → 32 ≤ l.val → L < l.val →
      ∀ k : ℤ, Nonempty (CapScheme l τ k) := by
  obtain ⟨L₁,h⟩ := uniform_trial_input ht
  obtain ⟨L₂,g⟩ := classical_jets ht
  refine ⟨max L₁ L₂,?_⟩
  intro l o hl e k
  obtain ⟨i,j⟩ := max_lt_iff.mp e
  obtain ⟨⟨_,x⟩,sm⟩ := h l o hl i
  have a := (g l o (by omega) j).2
  have trial := trial_coupled_iteration (by omega) ht x sm (fun n => (a n).1) k
  obtain ⟨q,γ,A,C,μ,E,H₀,gate,w,ready⟩ := setup_trial trial
  obtain ⟨p,m,f,b,u,r₀⟩ := choose_trial_inner w gate ready
  have r := trial_equips r₀
  obtain ⟨_,_,_,_,_,s⟩ := r.ready_along hl ht b

  obtain ⟨_,_,V,d,R,_,v,e,_,z⟩ := select_window hl ht b s
  rw [show d = 64*(d/64) by ring] at z
  exact ⟨p,γ,A,d/64,by positivity,⟨C,μ,b⟩,⟨m,f⟩,return_words z (by positivity) v⟩

#print axioms actual_caps

end YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover

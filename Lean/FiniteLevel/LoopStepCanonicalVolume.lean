import LoopStepCanonicalBands
/-!
# The actual fixed-observation volume bands for every integer level
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Step
open Reference Vacuum.Forest

namespace Canonical
open YMCS.Torus YMCS.Torus.Vacuum
open YMCS.Torus.Vacuum.Slice YMCS.Torus.Vacuum.Slice.Continuation
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
open Comparison Comparison.Window
open YMCS.HighForm
open Combined Combined.Axial Combined.Axial.RegularCover
open Forest.Repeated
open YMCS.AnalyticHistory YMCS.SeriesGradient Angular
open ScoreRows ScoreRows.Propagation ScoreRows.Propagation.Assembly
open ScoreRows.Propagation.Assembly.Moving


open YMCS.Torus.ObservationGrid YMCS.Depth
open ScoreRows.Propagation.Assembly.Smoothing.MatrixData.RootGauge
open Real

variable {l : ℕ+} {τ γ D V a F R : ℝ} {k : ℤ} {M : Shape} {n : ℕ}
    {p : Axial.Setup l τ k} {m H : ℕ} {Q : ℝ} {x y z : ℝ}

def VolumeBands (l : ℕ+) (τ : ℝ) (k : ℤ) (V : ℝ) :=
  ∀ a : ℝ, 0 < a → ∀ ε : ℝ, 0 < ε → ∀ L : ℝ, 0 < L → ∀ B : ℝ,
    BandCauchy l τ k a V ε L B

theorem volume {d C : ℝ} (hl : 2 ≤ l.val) (ht : 0 < τ)
    (inside : Inner p m) (tr : Tracing p γ D Q H)
    (v : 0 < V) (q : 0 < d) (r : ReturnControl p γ D V d C) :
    ∃ W, 0 < W ∧ VolumeBands l τ k W := by
  have z : 0 < d/64 := by positivity
  obtain ⟨W,f,x,y⟩ := ledger_radius v z C
  refine ⟨W,f,?_⟩
  intro a ha ε he L hL B
  have g : Tendsto (fun j : ℕ => (l.val:ℝ)^j*L) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < l.val by
      exact_mod_cast (by omega : 1 < l.val))).atTop_mul_const hL
  obtain ⟨j,h⟩ := (g.eventually
    (bands r inside z (by linarith) x y ha ht tr ε he)).exists
  exact BandCauchy.shift j (h _)

theorem selected {K μ D' C E K' : ℝ} {m' : ℕ+}
    (hl : 32 ≤ l.val) (ht : 0 < τ)
    (budget : FoldBudget l k p.t p.c (rateOut p.s₂) γ D K μ)
    (ready : ReadyAlong p (p.dataAt γ D) m' D' C E K')
    (inside : Inner p m) (tr : Tracing p γ D Q H) :
    ∃ W, 0 < W ∧ VolumeBands l τ k W := by
  obtain ⟨_,_,_,_,_,_,v,q,_,r⟩ := select_window hl ht budget ready
  exact volume (by omega) ht inside tr v q r

open YMCS.Descent in
theorem actual (ht : 0 < τ) :
    ∃ L : ℝ, ∀ l : ℕ+, Odd l.val → 32 ≤ l.val → L < l.val →
      ∀ k : ℤ, ∃ V : ℝ, 0 < V ∧ VolumeBands l τ k V := by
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
  have tr : Tracing p γ A E H₀ := ⟨u,⟨C,μ,b⟩,r₀,a⟩
  exact selected hl ht b s f tr

end Canonical

end Step

#print axioms Step.Canonical.volume
#print axioms Step.Canonical.selected
#print axioms Step.Canonical.actual

end YMCS.Torus.WilsonLoop.Time

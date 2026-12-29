import LoopStepNarrowReserve
/-!
# An arbitrary auxiliary clipping scale in the actual fixed-level iteration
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

open ScoreRows.Propagation.Assembly.Moving.Sequence
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
open YMCS.Degrees YMCS.ClassicalTail
open YMCS.Ward YMCS.Vertices
open Retained
open Smoothing.MatrixData Criterion VacuumDensity Inputs
variable {l : ℕ+} {τ L₀ d₁ d₂ : ℝ} {k : ℤ}



/-- The fixed-level coupled iteration of DepthDeck, with the reserve
chosen only after prescribing both a high cap and a physical low radius. -/
theorem narrow (e₁ : 0 < d₁) (e₂ : 0 < d₂) (hl : 2 ≤ l.val) (ht : 0 < τ)
    (dsk : TrialDisk l τ L₀) (smooth : SmallResponse l τ)
    (lim : ∀ n, RootGauge.FormLimit l τ n) (k : ℤ) : Narrow d₁ d₂ l τ k := by
  obtain ⟨s₁,s₂,C₁,A₀,α,p,D,K,R,D₀,δ₀,J₀,ρ,t,μ,Λ,D₁,D₂,θ,H,tune,gate,eq,sel⟩ :=
    tuned_trial_pair dsk
  let L := addAll s₁ α θ C₁ k
  let T := Propagation.Assembly.Moving.Sequence.target l s₂.r H 0 L
  obtain ⟨a,d,v,C₂,C₃,p₂,p₃,ha,ad,hd,hv,_,all⟩ := sel k
  obtain ⟨σ,L₁,y,m,H₁,W,q,core⟩ :=
    common_core p s₁.disk.data.pos D J₀ hl ht tune gate.pos
  obtain ⟨u₁,c₀,t₀,h₁,hc,hp₀,hd₁,lower⟩ := lower_test core hl ht smooth
  obtain ⟨ρ₁,B,y₁,η,win⟩ := WilsonFree.window_exists
  obtain ⟨b,c,r,ε,ll,r',ins,cap,ker,sm,ready⟩ :=
    reserve_pair s₂ gate (lt_min ha (div_pos e₂ gate.pos)) (lt_min hv e₁)
      win.pos h₁ (fixedAll s₁ k R K + T)
  have le := ll.trans (min_le_left _ _)
  have le₁ := ll.trans (min_le_right _ _)
  have le₂ := (le_div_iff₀ gate.pos).mp
    ((r'.strict.le.trans r'.stays).trans (min_le_right _ _))
  have res := widen r' (min_le_left _ _)
  obtain ⟨cost,freq,pair⟩ := priced_both gate p
    (res.strict.trans_le res.stays |>.trans ad |>.trans hd).le sm
    (show 0 ≤ max (scaleLog l α Λ θ) (priceAt K R ρ) from le_max_of_le_left (abs_nonneg _)) k s₂
  obtain ⟨m₀,r₀,h₀,u⟩ :=
    common_entry p s₁.disk.data.pos D J₀ hl ht tune gate res.live res.scale
  obtain ⟨Z,g⟩ := eventually_atTop.1 (inner_eventually gate.pos (res.live.trans res.strict) core.width)
  let B₀ := max 1 (max Z (ε⁻¹^2))
  let C₀ := linkCost k ρ₁ B y₁ T y L₁
  refine ⟨s₁,s₂,R,K,t,a,b,c,r,d,ε,L,T,C₂,C₃,α,max (scaleLog l α Λ θ) (priceAt K R ρ),cost,freq,max 2 m₀,r₀,max 0 C₀,c₀,t₀,B₀,K*ρ^3,H,
    p₂,p₃,gate,ad,hd,le_max_left _ _,h₀,le_max_left _ _,hc,hp₀,hd₁,
    le_max_left _ _,le₁,le₂,res,pair,?_⟩
  intro n M β base
  have hp : 0 < β := zero_lt_one.trans_le ((le_max_left 1 _).trans base)
  have large := (max_le_iff.mp base).2
  have low : (Real.sqrt β)⁻¹ ≤ ε :=
    (inv_le_comm₀ (Real.sqrt_pos.mpr hp) res.scale).mpr
      (Real.le_sqrt_of_sq_le (max_le_iff.mp large).2)
  obtain ⟨z,S,W,e,f,past,links,_,_,run⟩ := all n M β hp (low.trans le)
  have bound (i : ℕ) (j : i < n) : temperature (z (i+1)) ≤ ε := by
    have h := (monotone_temperature p past (by rw [f]; exact hp) (i+1) j).2
    unfold temperature at h
    rw [f] at h
    exact h.trans low
  have pos (i : ℕ) (hi : i ≤ n) : 0 < (z i).coupling := by
    rw [past_coupling p past i hi,f]
    positivity
  refine ⟨z,W,e,f,fun i hi => by rw [past_coupling p past i hi,f],?_,
    fun N => RootGauge.classical_cube gate.pos lim _ N,?_,prepared hl tune ht res.live res.strict ker eq past links bound ready,?_⟩
  · intro i hi
    obtain ⟨_,d,b₀⟩ := Route.ends p s₁.disk.data.pos (past.2.1 i hi)
    exact ⟨Inputs.reached p s₁.disk.data.pos (past.2.1 i hi),d,
      fun j => (boundNorm _ _).trans (b₀ j)⟩
  · exact constant_trial_description (run _ (fun i hi => ⟨bound i hi,le⟩)) gate.pos ha ad hd
      res p₃ pos (fun i hi => ⟨bound i hi,le_rfl⟩)
  · intro tall book I J T' plan bal loc
    have wide : Forest.Wide (z n).grid := fun i => (le_max_left 2 m₀).trans (tall i)
    have temps (j : ℕ) (hj : j ≤ n) : InnerReady t b (z j).coupling y := by
      apply g β (max_le_iff.mp large).1
      rw [past_coupling p past j hj,f]
      exact le_mul_of_one_le_right hp.le (one_le_pow₀ (by exact_mod_cast l.property))
    refine ⟨plan.forward u past.2.1 (fun _ _ => le_rfl)
      (fun i => (le_max_right 2 m₀).trans (tall i)),fun C' hC => ?_⟩
    have hist := plan.history_ball (hσ := core.rate) bal le_rfl loc (ad.trans hd).le ad res
      ins win past.2.1 core.disk core.width core.cost wide temps
      (fun j hj _ => lower cap (past.2.1 j hj))
    exact plan.raise_price hist ((le_max_right 0 C₀).trans hC)


end Canonical

end Step

#print axioms Step.Canonical.narrow

end YMCS.Torus.WilsonLoop.Time

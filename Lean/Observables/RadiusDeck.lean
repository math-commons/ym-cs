import RadiusPair

/-!
# DepthDeck and DepthEquip retaining the joint radius constraint
-/
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
noncomputable section
namespace YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
variable {l : ℕ+} {M : Shape} {β τ : ℝ}
    {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
variable {r b t σ q d : ℝ}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
variable {B : Branch l M β τ A} {a₁ : ℝ} {hr : 0 ≤ a₁}
  {X : Slot l M → OutputSeries M}

open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
variable {ρ y K D : ℝ}

open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
variable {z : ℝ} {Y : Displacement l M} {V Z : SeriesMat l M}
  {L : JointLift l M} {u : AngleSlot M → ℝ} {x : Slot l M → ℝ}

variable {m H α Λ δ ε : ℝ} {P : Field (fine l M) → ℝ} {Q : Field M → ℝ}
    {E : Branch l M β τ P}

open Comparison Comparison.Window
open MeasureTheory Angular
open Forest (Profile LawIndex component)
variable {J : Laws (fine l M)} {T : Profile (fine l M)} {W₀ : Comparison.Window l M}

variable {m₁ H₁ : ℝ} {s₁ s₂ : Scale l m₁ H₁} {R : ℝ}
  {S : YMCS.AnalyticHistory.Map (fine l M) M}
  {h : 0 < r} {D₀ δ₀ J₀ D₁ D₂ μ ν θ : ℝ}
open Propagation.Assembly.Moving.Sequence (Level Prefix Coupled Sub)

open YMCS.Ward YMCS.Vertices
open Propagation.Assembly.Moving.Sequence
open Retained
variable {A₀ : Frame.Chart} {v w : Level} {U U' : Sub v w} {n : ℕ}
  {k : ℤ} {cuts : ℕ → ℝ} {N : Shape} {β₀ d₀ ξ L₀ T₀ : ℝ} {T₁ : Parameters}


variable {j : ℤ} {C₁ : ℝ}

open TwoFields.Coarse (rawHigh highPrice trimRows)


open TwoFields (Key toll Anchors)
open YMCS.Occurrence (power)
variable {s : Scale l m H} {I : Type} {p : I → Point (fine l M) 1}
  {G : TwoFields.Source l M I}

variable {z₀ : ℕ → Level} {book : Ledger z₀} {C₂ C₃ a : ℝ}
  {i j₀ : ℕ} {I₁ J₁ : Laws v.grid} {T' : Profile v.grid}

variable {bgt : Comparison.Budget}

variable {c : ℝ}

open Forest.Fold (roomier)
variable {test : RecordTest} {m₀ : ℕ}

variable {m' : ℕ+} {S₀ : Setup l τ k}
open Forest (count Reference Tall)

open Forest.Repeated


open Smoothing.MatrixData Criterion VacuumDensity Inputs
variable {α₀ : ℝ} {ha : 0 < α₀} {W : ∀ i, Sub (z₀ i) (z₀ (i+1))}
  {m₂ : ℕ} {r₀ c₀ t₀ η ρ₁ y₁ B₀ C₀ R₀ L₁ r₁ : ℝ}

def TestedSmall (P₀ : ℝ → ℝ → Prop) (l : ℕ+) (τ : ℝ) (k : ℤ) :=
  ∃ (s₁ s₂ : Scale l 1 1) (R K t a b c r d ε L T C₂ C₃ : ℝ)
    (γ D cost μ : ℝ) (m₀ : ℕ) (r₀ C₀ c₀ t₀ B₀ P : ℝ) (H₀ : ℕ),
    0 ≤ C₂ ∧ 0 ≤ C₃ ∧ Gate t ∧ P₀ s₂.r t ∧ a < d ∧ d < 1 ∧
    2 ≤ m₀ ∧ 0 < r₀ ∧ 0 ≤ C₀ ∧ 0 < c₀ ∧ 0 < t₀ ∧ t₀+2*c₀^2 ≤ 1 ∧ 1 ≤ B₀ ∧
    Reserve t a b c r s₂ ε ∧
    FoldBudget l k t c (rateOut s₂) γ D cost μ ∧
    ∀ (n : ℕ) (M : Shape) (β : ℝ), B₀ ≤ β →
    ∃ (z : ℕ → Level) (W : ∀ i, Sub (z i) (z (i+1))),
      (z n).grid = M ∧ (z n).coupling = β ∧
      (∀ i ≤ n, (z i).coupling = β*l.val^(n-i)) ∧
      (∀ i ≤ n, Inputs.Stage l τ i (z i).grid (z i).coupling (z i).cov (z i).action ∧
        Describes t (z i).coupling (z i).action (z i).rows ∧ ∀ j, ‖tail (z i).rows j‖ ≤ P) ∧
      (∀ N, RootGauge.ClassicalCube l τ t P N) ∧
      TrialEnergyRun s₁ s₂ R K t a b c r d τ L T C₂ C₃ k n H₀ z W (fun _ => ε) ∧
      PrefixBounds s₁ s₂ τ t b c R K ε γ D T k n z ∧
      HistoryTests s₁ s₂ R K t a b c d ε τ L T k n z m₀ r₀ C₀ c₀ t₀

/-- The usual choice of constant cuts, now retaining the bounds from
each coupled classical prefix. The choices precede all boxes and depths. -/
theorem iteration_small (P₀ : ℝ → ℝ → Prop) (cap₀ : NearZero P₀) (hl : 2 ≤ l.val) (ht : 0 < τ)
    (dsk : TrialDisk l τ L₀) (smooth : SmallResponse l τ)
    (lim : ∀ n, RootGauge.FormLimit l τ n) (k : ℤ) : TestedSmall P₀ l τ k := by
  obtain ⟨s₁,s₂,C₁,A₀,α,p,D,K,R,D₀,δ₀,J₀,ρ,t,μ,Λ,D₁,D₂,θ,H,tune,gate,small₀,eq,sel⟩ :=
    tuned_limited P₀ cap₀ dsk
  let L := addAll s₁ α θ C₁ k
  let T := Propagation.Assembly.Moving.Sequence.target l s₂.r H 0 L
  obtain ⟨a,d,v,C₂,C₃,p₂,p₃,ha,ad,hd,hv,_,all⟩ := sel k
  obtain ⟨σ,L₁,y,m,H₁,W,q,core⟩ :=
    common_core p s₁.disk.data.pos D J₀ hl ht tune gate.pos
  obtain ⟨u₁,c₀,t₀,h₁,hc,hp₀,hd₁,lower⟩ := lower_test core hl ht smooth
  obtain ⟨ρ₁,B,y₁,η,win⟩ := WilsonFree.window_exists
  obtain ⟨b,c,r,ε,le,res,ins,cap,ker,sm,ready⟩ :=
    reserve_pair s₂ gate ha hv win.pos h₁ (fixedAll s₁ k R K + T)
  obtain ⟨cost,freq,pair⟩ := priced_both gate p
    (res.strict.trans_le res.stays |>.trans ad |>.trans hd).le sm
    (show 0 ≤ max (scaleLog l α Λ θ) (priceAt K R ρ) from le_max_of_le_left (abs_nonneg _)) k s₂
  obtain ⟨m₀,r₀,h₀,u⟩ :=
    common_entry p s₁.disk.data.pos D J₀ hl ht tune gate res.live res.scale
  obtain ⟨Z,g⟩ := eventually_atTop.1 (inner_eventually gate.pos (res.live.trans res.strict) core.width)
  let B₀ := max 1 (max Z (ε⁻¹^2))
  let C₀ := linkCost k ρ₁ B y₁ T y L₁
  refine ⟨s₁,s₂,R,K,t,a,b,c,r,d,ε,L,T,C₂,C₃,α,max (scaleLog l α Λ θ) (priceAt K R ρ),cost,freq,max 2 m₀,r₀,max 0 C₀,c₀,t₀,B₀,K*ρ^3,H,
    p₂,p₃,gate,small₀,ad,hd,le_max_left _ _,h₀,le_max_left _ _,hc,hp₀,hd₁,
    le_max_left _ _,res,pair,?_⟩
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



theorem setup_small {P₀ : ℝ → ℝ → Prop} (dsk : TestedSmall P₀ l τ k) :
    ∃ (p : Setup l τ k) (γ D cost μ P : ℝ) (H₀ : ℕ), Gate p.t ∧ P₀ p.s₂.r p.t ∧
      FoldBudget l k p.t p.c (rateOut p.s₂) γ D cost μ ∧ TrialEquipped p γ D P H₀ := by
  obtain ⟨s₁,s₂,R,K,t,a,b,c,r,d,ε,L,T,C₂,C₃,γ,D',cost,μ,m,x,C,u,v,B,P,H₀,
    p₂,p₃,h,small₀,ad,hd,w,i,e,p,j,u₀,g,res,budget,all⟩ := dsk
  obtain ⟨D,_,y⟩ := Forest.WilsonBall.initial_ball k
  obtain ⟨B₀,v₀⟩ := eventually_atTop.1 y
  let p₀ : Setup l τ k := {
    s₁ := s₁, s₂ := s₂, R := R, K := K, t := t, a := a, b := b, c := c, r := r, d := d
    ε := ε, L := L, T := T, C₂ := C₂, C₃ := C₃, m := m, r₀ := x, C := max C D
    c₀ := u, t₀ := v, B := max B B₀, p₂ := p₂, p₃ := p₃, pos := h.pos, ad := ad, hd := hd
    wide := w, small := i, cost := e.trans (le_max_left _ _), low := p, power := j
    large := g.trans (le_max_left _ _), room := res
    root := fun {_} hw {_} width =>
      v₀ _ ((le_max_right _ _).trans hw) width (le_max_right _ _) u₀
    run := by
      intro n M β b₁
      obtain ⟨z,W,t₁,t₂,prices,_,_,run,_,tests⟩ := all n M β ((le_max_left _ _).trans b₁)
      refine ⟨z,W,t₁,t₂,prices,run.forget,?_⟩
      intro tall book I J T plan pay loc
      obtain ⟨f,v⟩ := tests tall book I J T plan pay loc
      exact ⟨f,fun _ h => v _ ((le_max_left _ _).trans h)⟩
  }
  refine ⟨p₀,γ,D',cost,μ,P,H₀,h,small₀,budget,?_⟩
  intro n M β b₁
  obtain ⟨z,W,t₁,t₂,prices,st,cube,run,data,tests⟩ := all n M β ((le_max_left _ _).trans b₁)
  refine ⟨z,W,t₁,t₂,prices,st,cube,run,data,?_⟩
  intro tall book I J T plan pay loc
  obtain ⟨f,v⟩ := tests tall book I J T plan pay loc
  exact ⟨f,fun _ h => v _ ((le_max_left _ _).trans h)⟩

#print axioms iteration_small
#print axioms setup_small

end YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial

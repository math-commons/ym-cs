import LoopMarkedAllPrices
/-!
# A positive tunable guard after selection of the rate and angular radius

The trial construction is the one of LoopMarkedRetune. A new scale parameter
η is chosen after the radius. Subsequent data use the original ξ budget.
-/
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
noncomputable section
namespace YMCS.Torus.WilsonLoop.Marked.Ball.Selection
open YMCS.Descent YMCS.Torus.Vacuum
open Slice Slice.Continuation Combined Combined.Axial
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
variable {a : ℝ} (hl : 2 ≤ l.val) (ht : 0 < τ) (room : Powers.Room l L₀)
    (f : SelectedDisk l τ L₀) (pa : 0 < a) (pξ : 0 < ξ)
    (pr₀ : 0 < r₀) (pt₀ : 0 < t₀) (P₀ : ℝ → ℝ → Prop) (cap : NearZero P₀)

include hl ht room f pa pξ pr₀ pt₀ cap in
theorem choose_guard (guard : ℝ → ℝ → ℝ) (pos : ∀ r t, 0 < guard r t) :
    ∃ η : ℝ, 0 < η ∧ η ≤ ξ ∧
      Chosen (fun r t => P₀ r t ∧ a*η/4*t ≤ guard r t) l τ L₀ a η r₀ t₀ := by
  obtain ⟨α₁,δ₁,C₁,ag,bg,_,grid⟩ := Retained.Path.actual_grid l
  obtain ⟨A₀⟩ := Frame.exists_chart
  obtain ⟨α,D,J,δ,p,_,j₀,δp,δs,s⟩ := f
  obtain ⟨γ,m,Λ,D₁,E,q,pg,f₁⟩ := Moving.choose l ht
  obtain ⟨r₁,p₁,near⟩ := cap
  let r := min (min α (min γ α₁)) (min r₀ r₁)
  have h : 0 < r := by unfold r; positivity
  obtain ⟨x,u⟩ := le_min_iff.mp (show r ≤ min (min α (min γ α₁)) (min r₀ r₁) from le_rfl)
  obtain ⟨b₁,z⟩ := le_min_iff.mp x
  obtain ⟨b₂,b₃⟩ := le_min_iff.mp z
  obtain ⟨r₂,r₃⟩ := le_min_iff.mp u
  obtain ⟨_,iv,R,D₀,σ,b,pr,d,_,hb,_,t⟩ := s r h b₁
  obtain ⟨κ,po,allow⟩ := budgets h A₀ l D D₀ R E J Λ q
  obtain ⟨s₁,⟨A₁⟩⟩ := Moving.setup l h zero_lt_one zero_lt_one
  have m₀ : s₁.r ≤ r := A₁.same.trans (mul_le_of_le_one_right h.le
    (one_div_le_one_div_of_le one_pos (by exact_mod_cast l.property) |>.trans (by norm_num)))
  obtain ⟨K,_,hi⟩ := t s₁.r s₁.disk.data.pos m₀
  obtain ⟨H,_,terms⟩ := Powers.weighted_windows s₁.disk.data.pos room pr j₀ δs
  obtain ⟨t₁,v₁,ok⟩ := near s₁.r s₁.disk.data.pos (m₀.trans r₃)
  have bound := lt_min bg (lt_min pt₀ v₁)
  have lim : ∀ᶠ ρ in 𝓝[>] (0:ℝ), ρ ≤ min δ₁ (min t₀ t₁) :=
    mem_nhdsWithin_of_mem_nhds (ge_mem_nhds bound)
  obtain ⟨ρ,w,ch,su₀,su,all,⟨tune,an⟩,sm₁,sm₂⟩ :=
    (hi.and ((f₁ r h b₂ D K R D₀ pr d).and
      (allow.and ((Moving.make_room A₁ D R E Λ q κ).and (terms.and
        ((tuning_again pr d δp K J σ b).and ((Retained.budget_at s₁ D R E r).and lim))))))).exists
  obtain ⟨fit,ready⟩ := w
  obtain ⟨q₁,q₂,q₃,resp,trans,run,pick⟩ := ready b hb le_rfl
  have hs := (uniform_ok l r Λ q).1
  let z := (ρ*σ)*b
  let η := min ξ (guard s₁.r z / (a*z/4))
  have pz : 0 < z := q₁
  have pη : 0 < η := lt_min pξ (div_pos (pos _ _) (by positivity))
  have gη : a*η/4*z ≤ guard s₁.r z := by
    rw [show a*η/4*z = η*(a*z/4) by ring]
    exact (le_div_iff₀ (by positivity : 0 < a*z/4)).mp (min_le_right _ _)
  refine ⟨η,pη,min_le_left _ _,?_⟩
  have aux : 0 < a*uniformRadius l r Λ q*η/4*((ρ*σ)*b) :=
    mul_pos (by positivity) q₁
  obtain ⟨s₂,eq,k,both⟩ := retune s₁ (lt_min (mul_pos po q₁) aux)
  obtain ⟨win,small⟩ := le_min_iff.mp both
  have rm := su _ q₁ q₂ _ k.le win
  have push : Pushes s₁ s₂ A₀ τ h D K R D₀ δ J ρ ((ρ*σ)*b) m Λ D₁ E q L₀ :=
    selected_feed h s₁ s₂ A₀ A₁ eq rm win (L₀ := L₀) hl fit q₂ q₃ ch su₀
  have path := guidance h ht hl hb fit iv resp trans run pick push
  obtain ⟨g₀,g₁⟩ := le_min_iff.mp (q₂.trans sm₂)
  obtain ⟨t₂,t₃⟩ := le_min_iff.mp g₁
  have dr := A₁.same
  refine ⟨s₁,s₂,C₁,A₀,r,h,D,K,R,D₀,δ,J,ρ,_,m,Λ,D₁,E,q,H,tune,admits_gate q₃ an,
    ⟨eq.symm ▸ ok _ q₁ t₃,eq.symm ▸ gη⟩,eq,⟨J,q₃,an⟩,t₂,by rwa [min_eq_left r₂],small,?_⟩
  exact select_trials ht hl ch.top q₃ an ch.lo eq (eq.le.trans m₀) dr (sm₁ _ q₁ q₂)
    ⟨ch.ready,fit.2.2.2.2.1,fit.2.2.2.2.2.1⟩ room
    (grid s₁.disk.data.pos (m₀.trans b₃) q₁ g₀) all path

#print axioms choose_guard
end YMCS.Torus.WilsonLoop.Marked.Ball.Selection

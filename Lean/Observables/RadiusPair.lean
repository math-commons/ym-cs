import ClassPass

/-!
# Keep an arbitrarily small spatial rate and angle radius in DepthTuning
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

def NearZero (P : ℝ → ℝ → Prop) :=
  ∃ r : ℝ, 0 < r ∧ ∀ s : ℝ, 0 < s → s ≤ r →
    ∃ h : ℝ, 0 < h ∧ ∀ t : ℝ, 0 < t → t ≤ h → P s t

theorem tuned_limited (P₀ : ℝ → ℝ → Prop) (cap : NearZero P₀) (input : TrialDisk l τ L₀) :
    ∃ (s₁ s₂ : Scale l 1 1) (C₁ : ℝ) (A₀ : Frame.Chart) (r : ℝ) (h : 0 < r)
      (D K R D₀ δ₀ J₀ ρ t μ Λ D₁ D₂ θ : ℝ) (w₀ : ℕ),
      Tuned R D₀ K ρ δ₀ ∧ Gate t ∧ P₀ s₂.r t ∧ s₂.r = s₁.r ∧
      TrialSelected C₁ s₁ s₂ A₀ τ h D K R D₀ δ₀ J₀ ρ t μ Λ D₁ D₂ θ L₀ w₀ := by
  obtain ⟨C₁,_,A₀,α,D,J,δ,m,Λ,D₁,E,q,p,g⟩ := input
  obtain ⟨r,v,small⟩ := cap
  have e : 0 < min α r := lt_min p v
  obtain ⟨R,D₀,σ,b₀,κ,_,b,_,f⟩ := g _ e (min_le_left _ _)
  obtain ⟨s₁,rate,K,H,_,_,z⟩ := f 1 1 zero_lt_one zero_lt_one
  obtain ⟨_,e₀⟩ := z.exists
  obtain ⟨_,_,_,_,_,_,_,first⟩ := e₀ b₀ b le_rfl
  obtain ⟨pr,d,δp⟩ := trial_signs first
  have sr : s₁.r ≤ r :=
    (rate.trans (mul_le_of_le_one_right e.le
      ((div_le_iff₀ (by positivity)).mpr (by simpa using
        (show (1:ℝ) ≤ l.val by exact_mod_cast l.pos))))).trans (min_le_right _ _)
  obtain ⟨h,ph,inside⟩ := small _ s₁.disk.data.pos sr
  obtain ⟨ρ,yes,⟨v₀,u⟩,bound⟩ := (z.and ((tuning_again pr d δp K J σ b₀).and
    ((ge_mem_nhds ph).filter_mono nhdsWithin_le_nhds))).exists
  obtain ⟨i,j,disk,s₂,eq,_,_,sel⟩ := yes b₀ b le_rfl
  refine ⟨s₁,s₂,C₁,A₀,_,e,D,K,R,D₀,δ,J,ρ,_,m,Λ,D₁,E,q,H,v₀,admits_gate disk u,?_,eq,sel⟩
  rw [eq]
  exact inside _ i (j.trans bound)

#print axioms tuned_limited

end YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial

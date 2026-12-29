import DeckSetup
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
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

namespace Combined
variable {j : ℤ} {C₁ : ℝ}

open TwoFields.Coarse (rawHigh highPrice trimRows)

namespace Axial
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

variable (p : Setup l τ k)
theorem sample_paired {γ D : ℝ} (ready : Equipped p γ D) (ht : 0 < τ) (b : p.B ≤ β)
    (n : ℕ) (m : ℕ) (g : p.m ≤ m) (M : Shape) (w : Forest.Tall m M) :
    ∃ a : p.Sample m n β, a.last = M ∧ p.Record β m n a ∧
      ∃ F, CutPath l τ p.t p.c p.b p.ε (rateOut p.s₂) γ D k n β F a.Y := by
  obtain ⟨z,W,e,v,js,run,pre,get⟩ := ready n M β b
  obtain ⟨u,_,bal,cost,sharp,_,seen⟩ := run
  obtain ⟨I,J,T,plan,loc,en,_,reg,_⟩ := seen n le_rfl
  have tall : Forest.Tall m (z n).grid := by rwa [e]
  obtain ⟨entry,all⟩ := get (fun i => g.trans (tall i)) u I J T plan bal loc
  have pair := schedule_pair p plan (all _ le_rfl) (v.ge.trans' b)
    (fun i => p.wide.trans (g.trans (tall i)))
  have chain := plan.chain ht entry
  have anchored := path_of_prefix pre bal le_rfl plan
  rw [v] at pair chain anchored
  exact ⟨⟨_,_,_,_,_,chain,tall,pair⟩,e,⟨z,u,I,J,T,plan,v,js,bal,cost,sharp,loc,en,reg,rfl,rfl⟩,_,anchored⟩


/-- Same histories for the comparison, the retained ball estimates
and entry. No agreement hypothesis on the two schedules. -/
theorem actual_centers {γ D cost μ : ℝ} (ready : Equipped p γ D)
    (bill₀ : FoldBudget l k p.t p.c (rateOut p.s₂) γ D cost μ)
    (hl : 2 ≤ l.val) (ht : 0 < τ) (m : ℕ+) (g : p.m ≤ m.val) (h : 4 ≤ m.val)
    (β : ℝ) (b : p.B ≤ β) (n : ℕ) :
    ∃ z : Boxes p m β n, Centers z (4*Forest.coverReserve cost μ 4 * count (halved m)) := by
  obtain ⟨X,x,p₁,F,s⟩ := sample_paired p ready ht b n m.val g _ (tall_double m)
  obtain ⟨Y,y,p₂,G,r⟩ := sample_paired p ready ht b n m.val g _ (tall_half m)
  let z : Boxes p m β n := ⟨X,Y,x,y,p₂,p₁⟩
  have d : Double Y.last X.last := z.double
  refine ⟨z,?_⟩
  have w := fold_centers ht p.room.live p.room.strict bill₀ r s d rfl Y.size h hl
  rw [← y]
  exact w

theorem double_cover (hl : 2 ≤ l.val) (ht : 0 < τ)
    (input : TestedCoupled l τ k) :
    ∃ (p : Setup l τ k) (A : ℝ), ∀ m : ℕ+, p.m ≤ m.val → 4 ≤ m.val →
      ∃ f : Family p m, ∀ β (h : p.B ≤ β) (n : ℕ),
        Centers (f β h n) (A * count (halved m)) := by
  obtain ⟨p,_,_,cost,μ,k₀,w⟩ := setup_both input
  refine ⟨p,4*Forest.coverReserve cost μ 4,?_⟩
  intro m e h
  have a := actual_centers p w k₀ hl ht m e h
  exact ⟨fun β r n => (a β r n).choose,fun β r n => (a β r n).choose_spec⟩

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation

import ForwardRecords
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


theorem entry_iteration (hl : 2 ≤ l.val) (ht : 0 < τ)
    (dsk : ThreeDisk l τ L₀) (k : ℤ) : EntryIteration l τ k := by
  obtain ⟨s₁,s₂,C₁,A₀,α,p,D,K,R,D₀,δ₀,J₀,ρ,t,μ,Λ,D₁,D₂,θ,H,tune,gate,sel⟩ :=
    tuned_three dsk
  let L := addAll s₁ α θ C₁ k
  let T := Propagation.Assembly.Moving.Sequence.target l s₂.r H 0 L
  obtain ⟨a,d,v,C₂,C₃,p₂,p₃,ha,ad,hd,hv,_,all⟩ := sel k
  obtain ⟨b,c,r,ε,le,res⟩ := reserve s₂ gate.pos ha hv
  obtain ⟨m₀,r₀,h₀,u⟩ :=
    common_entry p s₁.disk.data.pos D J₀ hl ht tune gate res.live res.scale
  refine ⟨s₁,s₂,R,K,t,a,b,c,r,d,ε,L,T,C₂,C₃,m₀,r₀,p₂,p₃,gate.pos,ad,hd,h₀,res,?_⟩
  intro n M β hp low
  obtain ⟨z,S,W,e,f,past,_,_,_,run⟩ := all n M β hp (low.trans le)
  have bound (i : ℕ) (j : i < n) : temperature (z (i+1)) ≤ ε := by
    have h := (monotone_temperature p past (by rw [f]; exact hp) (i+1) j).2
    unfold temperature at h
    rw [f] at h
    exact h.trans low
  have pos (i : ℕ) (hi : i ≤ n) : 0 < (z i).coupling := by
    rw [past_coupling p past i hi,f]
    positivity
  refine ⟨z,W,e,f,fun i hi => by rw [past_coupling p past i hi,f],?_,?_⟩
  · exact constant_description (run _ (fun i hi => ⟨bound i hi,le⟩)) gate.pos ha ad hd
      res p₃ pos (fun i hi => ⟨bound i hi,le_rfl⟩)
  · intro tall book I J T' plan
    exact plan.forward u past.2.1 (fun _ _ => le_rfl) tall

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation

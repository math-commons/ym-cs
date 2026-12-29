import DepthSettle

/-! Pass from coefficient identification at the joint origin to the
actual two-sheet partition criterion. -/
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
noncomputable section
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
namespace Combined.Axial
open Real
variable {l : ℕ+} {τ F D V a : ℝ} {k : ℤ} {M : Shape} {n : ℕ} {p : Setup l τ k}

open Forest.Repeated
namespace RegularCover

variable {N : Shape} {γ K μ σ T T₀ T₁ T₂ x y z : ℝ}
  {Q : ℕ → (ℕ → Level) → Prop}

variable {G H : Shape} {m : ℕ+} {B : ℝ} {j : ℕ}
variable {A C E b d ρ : ℝ} {u : Comparison.Budget}

variable {D' C' : ℝ} {m₀ : ℕ}

open Smoothing.MatrixData RootGauge YMCS.SignedCover.TiltDisk
variable {H₀ : ℕ} {P : ℝ} {J J' : Laws M} {X X' : CoreRows M}
open YMCS.OutputRow
open TwoFields.Coarse (trimRows highPrice)
open Metric
variable {S S' : YMCS.AnalyticHistory.Map (fine l M) M}
    {g g' : Change l M} {x y : YMCS.AnalyticHistory.Family M}
    {a b₁ u₁ : YMCS.AnalyticHistory.Family (fine l M)} {m : ℕ}
    {R L ε δ η B₀ : ℝ}
open YMCS.Vertices
open YMCS.MarkedIntegral (Bounded)
open TwoFields
variable {T : Parameters} {s : Scale l 1 1}
    {G G₁ G₂ : JointSource l M} {L₂ : JointLift l M}
    {I J₀ : Type}
open YMCS.Variation.Depth YMCS.PatchLaw
variable {α : ℝ} {U : AngleSlot M → ℝ} {X₀ : Slot l M → ℝ}
variable {z w : Sample p M p.T} {u v : ℕ → Sample p M p.T}
variable {r : ∀ i, Complete (u i)} {r' : ∀ i, Complete (v i)}

def JetTest (p : Setup l τ k) :=
  ∀ (M : Shape) (u v : ℕ → Sample p M p.T)
    (r : ∀ i, Complete (u i)) (r' : ∀ i, Complete (v i)) (f : ℝ),
    0 < f → Tendsto (fun i => (u i).F) atTop (𝓝 f) →
    (∀ i, (u i).F = (v i).F) →
    Tendsto (fun i => (u i).n) atTop atTop → Tendsto (fun i => (v i).n) atTop atTop →
    sharedInputs u v → atSourceJets r r' ∧ atDetJets r r'

lemma JetTest.added (a : JetTest p) : AddTest p := by
  intro M B ε e
  have k : catches (Sample.added (p := p) (M := M)) B ε := by
    apply uniform_of_shared
    intro u v n m eq ub h
    let r := fun i => Classical.choice (u i).complete
    let r' := fun i => Classical.choice (v i).complete
    obtain ⟨f,hf,φ,t,d⟩ := (isCompact_Icc (a := p.B) (b := B)).tendsto_subseq
      (x := fun i => (u i).F) fun i => ⟨(u i).above,ub i⟩
    have g : sharedInputs (u ∘ φ) (v ∘ φ) := by
      intro l j b w
      obtain ⟨x,y,z⟩ := h l j b w
      exact ⟨x,y.comp t.tendsto_atTop,z.comp t.tendsto_atTop⟩
    have q := fun i => eq (φ i)
    obtain ⟨s,w⟩ := a M (u ∘ φ) (v ∘ φ) (fun i => r (φ i)) (fun i => r' (φ i)) f
      (zero_lt_one.trans_le (p.large.trans hf.1)) d q
      (n.comp t.tendsto_atTop) (m.comp t.tendsto_atTop) g
    obtain ⟨j,x⟩ := (additions_close (u := u ∘ φ) (v := v ∘ φ) q (fun i => ub (φ i)) s w e).exists
    exact ⟨φ j,x⟩
  obtain ⟨δ,d,h,q⟩ := k
  refine ⟨δ,d,h,?_⟩
  intro n m c f F v w S S' g g' h h' x y i j r
  exact q ⟨n,F,S,g,x,h,i,v⟩ ⟨m,F,S',g',y,h',j,v⟩ c f rfl w r

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation

namespace YMCS.Descent
open Torus Torus.Vacuum Torus.ObservationGrid
open Torus.Vacuum.Slice.Continuation.Combined.Axial
open RegularCover

theorem jet_reduction {τ : ℝ} (ht : 0 < τ) (k : ℤ) :
    ∃ (l m : ℕ+) (r : Recipe l τ k) (s : Recipe m τ k)
      (P Q : ℝ → Shape) (R V W b d E E' : ℝ) (H H' : ℕ),
      Odd l.val ∧ Odd m.val ∧ 32 ≤ l.val ∧ 32 ≤ m.val ∧ Nat.Coprime l.val m.val ∧
      Measurement r P R V b ∧ Measurement s Q R W d ∧
      Tracing r.setup r.γ r.D E H ∧ Tracing s.setup s.γ s.D E' H' ∧
      (JetTest r.setup → JetTest s.setup → PartitionLimit k) := by
  obtain ⟨l,m,r,s,P,Q,R,V,W,b,d,E,E',H,H',o,j,hl,hm,c,i,n,tr,ts,h⟩ := addition_reduction ht k
  exact ⟨l,m,r,s,P,Q,R,V,W,b,d,E,E',H,H',o,j,hl,hm,c,i,n,tr,ts,
    fun a b => h a.added b.added⟩

end YMCS.Descent

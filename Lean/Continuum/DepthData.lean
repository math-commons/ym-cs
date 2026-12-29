import DepthCut
import DepthRelative
import TrialHigh

/-! Witnesses for the complete integral and the two deterministic factors.
All three readings refer to one physical step at the signed level. -/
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

def baseCharge (p : Setup l τ k) := Combined.fixed p.s₁ k 0 p.R p.K + p.T

def localResponse (p : Setup l τ k) (s : Transition l τ M)
    (v : YMCS.AnalyticHistory.Family (fine l M)) (G : JointSource l M) (b : ℝ) :=
  ∀ᶠ u in 𝓝 (0 : AngleSlot M → ℝ),
    ∃ W : Form (leftAction s.B (atField p.t (enter p.t u))),
      ∀ᶠ x in 𝓝 (0 : Slot l M → ℝ),
        let O := YMCS.HighForm.root W.symm
        let a := atField p.t (enter p.t u)
        let Φ := fun i => physicalFactor (leftAction s.B a) i (s.B.center (Vacuum.lift a))
          b (scaleHigh p.s₂) O x
        let y := fun z => angleAt s.B p.t (enter p.t u) (injection O (scaleHigh p.s₂) z)
        Continuation.response G b u x =
          Φ k * Φ 0 / Φ 0 * Complex.exp (sumAt v (y x) - sumAt v (y 0))

structure Complete (z : Sample p M p.T) where
  step : Transition l τ M
  depth : step.old.n = z.n
  coupling : step.old.β/l.val = z.F
  T : Parameters
  cut : T.δ = p.ε
  temp : T.t = (Real.sqrt z.F)⁻¹
  tuning : ∃ K, Tuning p.s₂ K T
  G : JointSource l M
  priced : Anchors p.s₂ (TwoFields.corners l M) (baseCharge p) G
  det₁ : YMCS.AnalyticHistory.Family M
  det₂ : YMCS.AnalyticHistory.Family M
  Λ : ℝ
  positive : 0 < Λ
  detPrice : YMCS.AnalyticHistory.fits p.s₂.disk.data.pos (det₁+det₂) p.L
  hess : HessianGerm step.B p.t Λ det₁
  pay : Payment step.B p.t k 0 det₂
  localEq : localResponse p step z.x G T.t
  Y : YMCS.AnalyticHistory.Family M
  high : YMCS.AnalyticHistory.fits p.s₂.disk.data.pos Y (p.C₂/z.F)
  acc : ∀ u, Propagation.Box u →
    (z.g z.x).removed + sumAt (z.g z.x).rows u = sumAt (det₁+det₂) u + sumAt Y u
  mix : ∀ u, Propagation.Box u →
    Complex.exp (sumAt Y u) = ∫ x, cutExp p.s₂ T G u x ∂cutMeasure T l M
  int : ∀ u, Propagation.Box u → Integrable (cutExp p.s₂ T G u) (cutMeasure T l M)

theorem Sample.complete (z : Sample p M p.T) : Nonempty (Complete z) := by
  have hf := z.pos
  rcases z with ⟨n,F,S,g,x,physical,fee,above⟩
  change 0 < F at hf
  obtain ⟨U,inv⟩ := fee.2
  cases physical with
  | @intro β C A S g inst B T stage ok cut temp bill data =>
    obtain ⟨G₁,G₂,G₀,V,L,H₀,H₂,Λ,C₁,w,pt,ht,hlam,hl,eq,k',le,a,b,c,lift,hess,pay,d,rfl⟩ := data
    have old := Inputs.solved stage
    let G := joined G₁ G₂ G₀ + TwoFields.inserted x L
    have r := Combined.joint_cost eq a b c k' fee.1.1
    have h : Anchors p.s₂ (TwoFields.corners l M) (C₁+p.T) G :=
      ⟨fun i => (r.price i).trans (add_le_add_left le _),r.starts⟩
    obtain ⟨Y,f,_,e⟩ := trial_high_mix pt ht old a b c lift hl eq k' le w d.1 d.2 fee.1.1 inv
    rw [bill,temp,inv_pow,Real.sq_sqrt hf.le,← div_eq_mul_inv] at f
    refine ⟨⟨⟨⟨n,β,C,A,stage⟩,B,ok⟩,rfl,rfl,T,cut,temp,⟨_,w.toTuning⟩,G,r,H₀,H₂,Λ,
      hlam,d.1,hess,pay,trial_high_germ a b c lift eq k' fee.1.1 inv _,Y,f,
      fun u hu => (e u hu).1,fun u hu => (e u hu).2.trans (cut_identity w h hu),
      fun u hu => cut_integrable w.toTuning hu G⟩⟩

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation

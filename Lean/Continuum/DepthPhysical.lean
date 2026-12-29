import DepthIntegrand

/-! Differentiate the entire physical cut at fixed chart and temperature.
The two normalizations are evaluations of the very same stored rule. -/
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

lemma Physical.entire_factor (h : Physical p n M F S g)
    (a x : YMCS.AnalyticHistory.Family (fine l M)) (u : AngleSlot M → ℝ)
    (hu : Propagation.Box u) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ ∀ z : ℂ, Live p p.T (a+z • x) →
      f z = (g (a+z • x)).factor (unitPoint u hu) := by
  cases h with
  | @intro β C A S g _ B T stage ok cut temp bill data =>
    obtain ⟨G₁,G₂,G₀,V,L,H₀,H₂,Λ,C₁,w,pt,ht,_,hl,eq,k,le,b,c,d,lift,_,_,det,rfl⟩ := data
    let v := Conversion.coord (unitPoint u hu)
    have hv (i) : ‖v i‖ ≤ 1 := (unitPoint u hu).le _
    let Y := joined G₁ G₂ G₀
    have hL : ∀ i, ‖L i‖ ≤ 1 := fun i => (boundNorm _ _).trans (b.shifted eq i)
    have df := integral_affine T p.s₂ w.toTuning v hv (Y + TwoFields.inserted a L)
      (TwoFields.inserted x L)
    refine ⟨_,df.const_mul (Complex.exp (sumAt (H₀+H₂) u)),?_⟩
    intro z fit
    have r := Combined.joint_cost eq b c d k fit.1.1
    have t : Anchors p.s₂ (TwoFields.corners l M) (C₁+p.T)
        (Y + TwoFields.inserted (a+z • x) L) :=
      ⟨fun i => (r.price i).trans (add_le_add_left le _),r.starts⟩
    unfold addIncoming
    rw [history_factor t w _ hu,mix_eq t w hu]
    unfold mixIntegral
    rw [TwoFields.Coarse.read p.s₂ _ _ t w v hv,inserted_affine _ _ _ hL,← add_assoc]

lemma Physical.exact_factor (h : Physical p n M F S g) (u : 0 < F)
    (w : Live p p.T a) (q : AngleSlot M → ℝ) (b : Propagation.Box q) :
    (g a).factor (unitPoint q b) = Complex.exp (g a).removed * Complex.exp (sumAt (g a).rows q) := by
  obtain ⟨D,e⟩ := w.2
  obtain ⟨_,_,v,_⟩ := (h.accounts u).2.1 a w.1.1 D e
  rw [← Complex.exp_add,← unit_total _ b]
  exact (v.proof.2 _).symm

theorem physical_analytic (p : Setup l τ k) : TrialAnalytic p := by
  intro M n F S g h u a x R w q
  have hz : Propagation.Box (0 : AngleSlot M → ℝ) := fun _ => by simp
  have b := unit_box (q.property.trans (smaller p).le)
  obtain ⟨f,df,j⟩ := h.entire_factor a x _ b
  obtain ⟨f₀,df₀,j₀⟩ := h.entire_factor a x _ hz
  have z₀ (z) (v : z ∈ ball (0:ℂ) R) : f₀ z = Complex.exp (g (a+z • x)).removed := by
    rw [j₀ z (w z v),h.exact_factor u (w z v)]
    simp only [sumAt,(h.correction u (w z v)).1.2.1,sum_const_zero,Complex.exp_zero,mul_one]
  have t : DifferentiableOn ℂ (fun z => f z / f₀ z) (ball (0:ℂ) R) :=
    df.differentiableOn.div df₀.differentiableOn
      (fun z v => by rw [z₀ _ v]; exact Complex.exp_ne_zero _)
  apply t.congr
  intro z v
  rw [j _ (w z v),h.exact_factor u (w z v),z₀ _ v,mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
  rfl

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation

import DepthNormalize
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
variable {G : Shape}
open VacuumDensity VacuumDensity.Mixed VacuumDensity.Mixed.Susceptibility YMCS.Variation
open YMCS.Variation.Depth YMCS.Stationary YMCS.Stationary.Reduced
variable {t : ℝ}

variable {r s : ℕ → Transition l τ M} {c : ℝ}

variable {β : ℝ} {V₀ : Field (fine l M) → ℝ}
    {u v : ℕ → Sample p M p.T} {z : Sample p M p.T}
    {a₁ : ∀ i, Complete (u i)} {a₂ : ∀ i, Complete (v i)}

open YMCS.HighForm.Depth

lemma payment_joint (gate : Gate t) (ht : 0 < τ) (h : Converging l τ)
    (a : Grows r) (b : Grows s) (k : ℤ) :
    YMCS.Variation.Depth.Together (fun i => paymentAt t k (r i)) (fun i => paymentAt t k (s i)) := by
  have q := high_together gate ht (fun n => (h n).2) a b
  have g := q.postBase (fun i => high_zero _ _) (fun i => high_zero _ _) (det_field k (raw_regular 0))
  have e : ContDiffAt ℝ ω (fun u : Vars M => (determinant k (expPoint t u))⁻¹) 0 :=
    (det_field k (exp_at t 0)).inv (by rw [exp_zero]; exact det_nz _ _)
  unfold paymentAt
  simp only [div_eq_mul_inv]
  exact g.times (YMCS.Variation.Depth.Together.same e)

lemma normal_joint (gate : Gate t) (ht : 0 < τ)
    (h : YMCS.Variation.Depth.Together (fun i => off t (r i)) (fun i => off t (s i))) :
    YMCS.Variation.Depth.Together (fun i u => hd (curvature t (r i) 0) * (hd (curvature t (r i) u))⁻¹)
      (fun i u => hd (curvature t (s i) 0) * (hd (curvature t (s i) u))⁻¹) := by
  obtain ⟨A,a,b⟩ := (h.normal.jets 1).base (by simp)
  have k := curvature_limit (r := r) gate ht h.fst a
  have g := h.normal.postAt a b (hd_reg _) (fun i => hd_reg _) (fun i => hd_reg _)
  have q := h.normal.postAt a b ((hd_reg _).inv (hd_unit k))
    (fun i => (hd_reg _).inv (hd_unit (curvature_good gate ht _ (h.fst i))))
    (fun i => (hd_reg _).inv (hd_unit (curvature_good gate ht _ (h.snd i))))
  exact g.freeze.times q

lemma det_joint (gate : Gate t) (ht : 0 < τ) (h : Converging l τ)
    (a : Grows r) (b : Grows s) (k : ℤ) :
    YMCS.Variation.Depth.Together (fun i => detResponse t k (r i)) (fun i => detResponse t k (s i)) := by
  let v := determinant k (1 : Field (fine l M)) / determinant k (1 : Field M)
  have y (w : Transition l τ M) : paymentAt t k w 0 = v := by
    rw [paymentAt,high_zero,raw_zero,exp_zero]
  have q := payment_joint gate ht h a b k
  have t₀ := q.freeze.inverse (b := v) (div_ne_zero (det_nz _ _) (det_nz _ _))
    (fun i => y (r i)) (fun i => y (s i))
  have m := (q.times t₀).post (f := fun z : ℂ => z^2) (contDiff_id.pow _)
  unfold detResponse
  simp only [div_eq_mul_inv]
  exact m.times (normal_joint gate ht (off_together gate ht h a b))

lemma det_zero_read (a : Complete z) : readTotal a.det 0 = 0 := by
  rw [read_eq _ (fun _ => by simp),Complete.det,read_trim _ (fun _ => by simp),sub_self]

lemma det_jets (gate : Gate p.t) (ht : 0 < τ) (h : Converging l τ)
    (a : Grows (fun i => (a₁ i).step)) (b : Grows (fun i => (a₂ i).step)) :
    atDetJets a₁ a₂ := by
  have q := det_joint gate ht h a b k
  have g := off_together gate ht h a b
  have z := q.logarithm (fun i => contDiffAt_const.mul (read_smooth (a₁ i).det))
    (fun i => contDiffAt_const.mul (read_smooth (a₂ i).det))
    (fun i => by simp only [det_zero_read,mul_zero]) (fun i => by simp only [det_zero_read,mul_zero])
    (fun i => (a₁ i).det_germ gate ht (g.fst i)) (fun i => (a₂ i).det_germ gate ht (g.snd i))
  have e := z.post (f := fun z : ℂ => z/2) (contDiff_id.div_const _)
  have j : YMCS.Variation.Depth.Together (fun i => readTotal (a₁ i).det) (fun i => readTotal (a₂ i).det) :=
    e.congr (fun i => Eventually.of_forall fun w => by rw [Function.comp_apply]; ring)
      (fun i => Eventually.of_forall fun w => by rw [Function.comp_apply]; ring)
  exact j.jets

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation

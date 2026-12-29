import DepthJump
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

def stillAt (w : Args l M) : Args l M := (w.1,0)

def waveEnergy (t z : ℝ) (s : Transition l τ M) (w : Args l M) : ℂ :=
  ((-(off t s (shiftPoint t z s w) - off t s (noShift l M w) - freeTerm z w.2) : ℝ) : ℂ)

def waveFactor (t z b : ℝ) (s : Transition l τ M) (k : ℤ) (w : Args l M) :=
  Complex.exp (((b^2:ℝ):ℂ)⁻¹ * waveEnergy t z s w) *
    (determinant k (rawPoint (rawPath t z s w)) / determinant k (rawPoint (rawPath t z s (stillAt w))) *
      (haarSin (shiftPoint t z s w).2:ℂ))

lemma wave_at_zero (t z b : ℝ) (s : Transition l τ M) (k : ℤ) :
    waveFactor t z b s k 0 = 1 := by
  have e : stillAt (0 : Args l M) = 0 := rfl
  have z₀ : freeTerm z (0 : Slot l M → ℝ) = 0 := by
    rw [freeTerm,show vector (0 : Slot l M → ℝ) = 0 from rfl]; simp
  simp only [waveFactor,waveEnergy,e,shift_zero,show noShift l M 0 = 0 from rfl,sub_self,
    Prod.snd_zero,z₀,neg_zero,Complex.ofReal_zero,mul_zero,Complex.exp_zero,raw_zero_at,raw_zero,
    div_self (det_nz _ _),one_mul]
  simp [haarSin]

lemma wave_energy_joint (gate : Gate t) (ht : 0 < τ)
    (h : YMCS.Variation.Depth.Together (fun i => off t (r i)) (fun i => off t (s i))) (z : ℝ) :
    YMCS.Variation.Depth.Together (fun i => waveEnergy t z (r i)) (fun i => waveEnergy t z (s i)) := by
  have a := h.comp (shift_together gate ht h z) (fun _ => shift_zero _ _ _)
    (fun _ => shift_zero _ _ _)
  have j : ContDiffAt ℝ ω (noShift l M) 0 := contDiffAt_fst.prodMk contDiffAt_const
  have o := h.pre j rfl
  have k : ContDiffAt ℝ ω (fun p : Args l M => freeTerm z p.2) 0 :=
    (contDiffAt_const.mul ((vector_at contDiffAt_snd).norm_sq ℝ)).div_const _
  exact ((a.prod o).prod (YMCS.Variation.Depth.Together.same k)).post
    (Complex.ofRealCLM.contDiff.comp (((contDiff_fst.fst.sub contDiff_fst.snd).sub contDiff_snd).neg))

lemma wave_weight_joint (gate : Gate t) (ht : 0 < τ) (h : Converging l τ)
    (a : Grows r) (b : Grows s) (z : ℝ) (k : ℤ) :
    YMCS.Variation.Depth.Together (fun i w => determinant k (rawPoint (rawPath t z (r i) w)) /
        determinant k (rawPoint (rawPath t z (r i) (stillAt w))) *
        (haarSin (shiftPoint t z (r i) w).2:ℂ))
      (fun i w => determinant k (rawPoint (rawPath t z (s i) w)) /
        determinant k (rawPoint (rawPath t z (s i) (stillAt w))) *
        (haarSin (shiftPoint t z (s i) w).2:ℂ)) := by
  have q := (raw_together gate ht h a b z).postBase (fun _ => raw_zero_at _ _ _)
    (fun _ => raw_zero_at _ _ _) (det_field k (raw_regular 0))
  have e : ContDiffAt ℝ ω (stillAt (l := l) (M := M)) 0 := contDiffAt_fst.prodMk contDiffAt_const
  have f (s : Transition l τ M) : determinant k (rawPoint (rawPath t z s (stillAt 0))) =
      determinant k (1 : Field (fine l M)) := by
    rw [show stillAt (0 : Args l M) = 0 from rfl,raw_zero_at,raw_zero]
  have d := (q.pre e rfl).inverse (det_nz _ _) (fun i => f (r i)) (fun i => f (s i))
  have i := (shift_together gate ht (off_together gate ht h a b) z).post contDiff_snd
  have g := i.postBase (fun j => congrArg Prod.snd (shift_zero t z (r j)))
    (fun j => congrArg Prod.snd (shift_zero t z (s j))) (haar_smooth l M)
  simp only [div_eq_mul_inv]
  exact (q.times d).times g

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation

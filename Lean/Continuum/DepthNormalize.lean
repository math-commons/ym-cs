import DepthFactors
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

def paymentAt (t : ℝ) (k : ℤ) (s : Transition l τ M) (u : Vars M) :=
  determinant k (rawPoint (highAt t s u)) / determinant k (expPoint t u)

lemma payment_nz (t : ℝ) (k : ℤ) (s : Transition l τ M) : paymentAt t k s 0 ≠ 0 := by
  rw [paymentAt,high_zero,raw_zero,exp_zero]
  exact div_ne_zero (det_nz _ _) (det_nz _ _)

lemma Complete.payment (gate : Gate p.t) (a : Complete z) :
    ∀ᶠ u in 𝓝 0, Complex.exp (sumAt a.det₂ u) = paymentAt p.t k a.step u := by
  have r := (exp_tends M p.t).eventually a.pay
  have e := (det_field k (exp_at (M := M) p.t 0)).continuousAt.eventually_ne
    (by rw [exp_zero]; exact det_nz _ _)
  filter_upwards [r,e,angular_inverse gate.pos,Propagation.boxes,
    (coarse_small gate M).eventually (selected_point a.step.B)] with u y nz b hu c
  rw [b] at y
  have d := y hu
  simp only [detPair,det_zero,mul_one] at d
  rw [paymentAt,highAt,c,coarseAt,gate.reads hu]
  exact (eq_div_iff nz).mpr ((mul_comm _ _).trans d)

def Complete.scale (a : Complete z) :=
  ((a.Λ⁻¹ ^ Fintype.card (Slot l M) : ℝ) : ℂ)

lemma Complete.scales (gate : Gate p.t) (ht : 0 < τ) (a : Complete z)
    (d : ContDiffAt ℝ ω (off p.t a.step) 0) :
    ∀ᶠ u in 𝓝 0, Complex.exp (sumAt a.det₁ u)^2 * (a.scale * hd (curvature p.t a.step u)) = 1 := by
  filter_upwards [(exp_tends M p.t).eventually a.hess,angular_inverse gate.pos,
    Propagation.boxes,op_read gate ht a.step d] with u y b hu c
  rw [b,← gate.reads hu] at y
  obtain ⟨W,q,_,h,e⟩ := y
  rw [Matrix.det_smul_of_tower,Complex.real_smul] at e
  rw [h,hd,c W]
  exact e

lemma Complete.total_square (gate : Gate p.t) (ht : 0 < τ) (a : Complete z)
    (d : ContDiffAt ℝ ω (off p.t a.step) 0) :
    ∀ᶠ u in 𝓝 0, Complex.exp (sumAt (a.det₁+a.det₂) u)^2 *
      (a.scale * hd (curvature p.t a.step u)) = (paymentAt p.t k a.step u)^2 := by
  filter_upwards [a.scales gate ht d,a.payment gate,Propagation.boxes] with u x y hu
  have g : sumAt (a.det₁+a.det₂) u = sumAt a.det₁ u + sumAt a.det₂ u := by
    simp only [sumAt,Pi.add_apply,← Scalar.read _ _ hu,map_add,sum_add_distrib]
  rw [g,Complex.exp_add,mul_pow,y,mul_comm (Complex.exp _ ^ 2),mul_assoc,x,mul_one]

lemma square_ratio {x y c a b u v : ℂ} (k : x^2*(c*a) = u^2) (q : y^2*(c*b) = v^2)
    (n : y ≠ 0) (w : v ≠ 0) (j : a ≠ 0) :
    (x/y)^2 = (u/v)^2 * (b * a⁻¹) := by
  rw [div_pow,div_pow,← div_eq_mul_inv,div_mul_div_comm]
  apply (div_eq_div_iff (pow_ne_zero _ n) (mul_ne_zero (pow_ne_zero _ w) j)).mpr
  rw [← k,← q]
  ring

def detResponse (t : ℝ) (k : ℤ) (s : Transition l τ M) (u : Vars M) :=
  (paymentAt t k s u / paymentAt t k s 0)^2 *
    (hd (curvature t s 0) * (hd (curvature t s u))⁻¹)

lemma Complete.det_germ (gate : Gate p.t) (ht : 0 < τ) (a : Complete z)
    (d : ContDiffAt ℝ ω (off p.t a.step) 0) :
    detResponse p.t k a.step =ᶠ[𝓝 0] Complex.exp ∘ (fun u => 2 * readTotal a.det u) := by
  have r := a.total_square gate ht d
  filter_upwards [r,a.scales gate ht d,Propagation.boxes] with u x y b
  have e : hd (curvature p.t a.step u) ≠ 0 := fun h => by rw [h,mul_zero,mul_zero] at y; exact zero_ne_one y
  rw [Function.comp_apply,two_mul,Complex.exp_add,← sq,read_eq _ b,det,read_trim _ b,
    Complex.exp_sub,detResponse]
  exact (square_ratio x r.self_of_nhds (Complex.exp_ne_zero _) (payment_nz _ _ _) e).symm

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation

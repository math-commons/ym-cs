import ProbeField
/-!
# All orders of right differences of the uncut Haar kernel
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.PureGuard
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.Level.Noise
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
open Schur.Window Schur.Window.Density
open ScoreRows.Propagation.VacuumDensity.Mixed
variable {l : ℕ+} {M : Shape} {r K ε β y h a : ℝ}
open ScoreRows.Propagation.VacuumDensity
open Slice.Continuation.Combined.Axial Smoothing.MatrixData

namespace Probe
variable {X : Type*} [Group X] {H : X → Prop} {A B : Set (X → ℝ)}
  {b d : ℝ} {i j n : ℕ}

open Matrix YMCS.LatticePaths

def rate (M : Shape) (β : ℝ) : ℝ := β * Fintype.card (Links M)
def weight (M : Shape) (β : ℝ) := normal β ^ Fintype.card (Links M)
lemma weight_pos (M : Shape) (β : ℝ) : 0 < weight M β := pow_pos (normal_pos _) _

lemma standard (β : ℝ) (U V : Field M) :
    std β (V * U) = exp (-(rate M β)) *
      exp (rate M β * entry (fun e => (U e).val) V) := by
  have hp : (Fintype.card (Links M) : ℝ) ≠ 0 := by positivity
  rw [← Real.exp_add, std]
  simp only [Slice.factor,← Real.exp_sum, defect, mul_sub, mul_one, neg_sub,
    sum_sub_distrib,← Finset.mul_sum, sum_const, card_univ, nsmul_eq_mul]
  congr 1
  unfold rate entry
  change (β*(∑ e, ((V e).val * (U e).val).trace.re / 2)) -
    (Fintype.card (Links M):ℝ) * β = _
  field_simp
  ring

lemma scale (L : List X) (f : X → ℝ) (c : ℝ) (x : X) :
    delta L (fun y => c*f y) x = c * delta L f x := by
  induction L generalizing x with
  | nil => rfl
  | cons g L ih => simp only [delta,jump,ih,mul_sub]

def price (M : Shape) (β h : ℝ) (n : ℕ) :=
  exp 2 / weight M β * (n.factorial * ((rate M β + 2)*h)^n)

theorem kernel_difference (hβ : 0 ≤ β) (hh : 0 < h)
    (L : List (Field M)) (hL : ∀ g ∈ L, Near h g)
    (U : Field (fine l M)) (V : Field M) :
    |delta L (kernel l M β U) V| ≤ price M β h L.length := by
  let Y := (YMCS.Torus.Vacuum.predict l M U)⁻¹
  let f := entry (fun e => (Y e).val)
  have hA : f ∈ letters M := ⟨_,fun e => (compact_unit (Y e)).le,rfl⟩
  have hr : 0 ≤ rate M β := by unfold rate; positivity
  have hw := weight_pos M β
  have eq : kernel l M β U =
      fun x => (exp (-(rate M β)) / weight M β) * exp (rate M β * f x) := by
    ext x
    rw [Slice.kernel, standard, div_mul_eq_mul_div]
    rfl
  rw [eq,scale,abs_mul,abs_of_pos (div_pos (exp_pos _) hw)]
  refine (mul_le_mul_of_nonneg_left ((stable_letters M hh).exponential L hL hA hr V)
    (by positivity)).trans ?_
  rw [← mul_assoc, div_mul_eq_mul_div,← Real.exp_add, neg_add_cancel_left, price]

#print axioms kernel_difference

end Probe

end YMCS.Level.PureGuard

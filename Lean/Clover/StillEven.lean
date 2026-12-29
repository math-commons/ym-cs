import StillRay
/-!
# An even physical exponential has zero total linear source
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

namespace Still
open Source Station
variable {ι α : Type} [Fintype ι] [Fintype α] {T : Input ι α r} {p : Vec ι} {c : ℂ}

open YMCS.Ward
lemma zero_of_even {f : ℝ → ℂ} {w : ℂ} (d : HasDerivAt f w 0)
    (s : ∀ᶠ t in 𝓝 (0:ℝ), f (-t) = f t) : w = 0 := by
  have u := d.scomp_of_eq (0:ℝ) (hasDerivAt_id' (0:ℝ)).neg (neg_zero.symm)
  have v := d.unique (u.congr_of_eventuallyEq (s.mono fun _ h => h.symm))
  simp only [neg_one_smul] at v
  linear_combination v / 2

lemma erase (hr : 0 < r) (T : Input ι α r) (p Y : Vec ι) (c : ℂ)
    (s : ∀ᶠ t in 𝓝 (0:ℝ),
      Complex.exp (c + field p ((-t) • Y) + sumAt T ((-t) • Y)) =
      Complex.exp (c + field p (t • Y) + sumAt T (t • Y))) :
    field (p + grad T 0) Y = 0 := by
  have z := zero_of_even (exponent hr T p Y c).cexp s
  exact (mul_eq_zero.mp z).resolve_left (Complex.exp_ne_zero _)

lemma pairing (p : Vec ι) (i : ι) (j : Axis) :
    field p (Source.axis i j) = p i j := by
  simp [field,Cut.dot,Source.axis,ite_and]

def pulse (i : Slice.Slot l M) (t : ℝ) := Slice.wave (t • Scalar.basis i)

lemma inserted (i : Slice.Slot l M) (t : ℝ) :
    realIn (pulse i t) = t • Source.axis i.1 i.2 := by
  funext j k
  change ((t * Scalar.basis i (j,k) : ℝ):ℂ) = t • Source.axis i.1 i.2 j k
  simp [Source.axis,Scalar.basis,Prod.ext_iff,Complex.real_smul]
  split <;> simp

lemma flip (i : Slice.Slot l M) (t : ℝ) :
    (fun j => Slice.high l M (fun _ => Link.flip i.2) j (pulse i t j)) = pulse i (-t) := by
  unfold pulse
  rw [reverse_wave,smul_neg,neg_smul]

lemma small_pulse (hr : 0 < r) (i : Slice.Slot l M) :
    ∀ᶠ t in 𝓝 (0:ℝ), pulse i t ∈ Comparison.Window.balls l M r := by
  have h : Continuous (fun t : ℝ => ‖t • pulse i 1‖) := by fun_prop
  have e (t : ℝ) : pulse i t = t • pulse i 1 := by
    unfold pulse
    rw [one_smul]
    rfl
  filter_upwards [h.continuousAt.eventually (gt_mem_nhds
    (by simpa using hr : ‖(0:ℝ) • pulse i 1‖ < r))] with t ht
  rw [e]
  exact fun j => (norm_le_pi_norm _ j).trans (le_of_lt ht)

#print axioms erase
#print axioms inserted
#print axioms flip
#print axioms small_pulse

end Still

end YMCS.Level.PureGuard

import BulkSample
set_option autoImplicit false
open Real Finset Filter
open scoped Topology Classical
namespace YMCS.Torus.ObservationGrid
noncomputable section
open Refinements
variable {l : ℕ+} {R g b s : ℝ} {k : ℤ} {L : Period}

open Bridge.Chart Vacuum.Forest.Coupling
open Vacuum.Slice.Continuation.Combined.Axial (doubled halved input_ratio)
variable {a : ℝ} {m : ℕ+} {M : Shape}

def logValue (β : ℝ) (k : ℤ) (m : ℕ+) (M : Shape) :=
  ShortTrace.normalized β k (log (Z (cube m) β k).re / Vacuum.Forest.count (cube m)) M

lemma convert_log (k : ℤ) (q : 0 < g) (p : 0 < a) (h : 2 ≤ m.val)
    (e : |a*m.val-R| ≤ a/2) (c : twin m M) :
    logValue (beta g a) k m M = log (partition g k (sample p h e c)).re := by
  let z := log (Z (cube m) (beta g a) k).re / Vacuum.Forest.count (cube m)
  have b : ShortTrace.normalized (beta g a) k z (cube m) = 0 := by
    rw [ShortTrace.normalized]
    unfold z
    rw [mul_div_cancel₀ _ (Vacuum.Forest.count_pos (cube m)).ne',sub_self]
  rw [subtract_log (positive_trace k) q,Complex.ofReal_re,log_exp,←renormalize g k _ z]
  change _ = ShortTrace.normalized (beta g a) k z M -
    _*ShortTrace.normalized (beta g a) k z (cube m)
  rw [b,mul_zero,sub_zero]
  rfl

lemma surplus_eq (β : ℝ) (k : ℤ) (m : ℕ+) :
    2*log (Z (halved m) β k).re - log (Z (doubled m) β k).re =
      2*logValue β k m (halved m) - logValue β k m (doubled m) := by
  have b : Vacuum.Forest.count (doubled m) = 2*Vacuum.Forest.count (halved m) :=
    input_ratio 1 0 m
  rw [logValue,logValue,ShortTrace.normalized,ShortTrace.normalized,b]
  ring

end
end YMCS.Torus.ObservationGrid

import NewtonExtension
import UnitArea
import PriceCycle
set_option autoImplicit false
open Real Finset Filter
open scoped Topology Classical
namespace YMCS.Torus.ShortTrace
noncomputable section
variable {n m q u k i j r : ℕ} {x : ℝ} {f g : ℕ → ℝ} {A B : ℝ}
variable {L R F C ε δ c w y : ℝ}
variable {X Y H : ℝ}
variable {U : Family}

open Bridge.Chart ObservationGrid
open Vacuum.Slice.Continuation (inputGrid)
open Vacuum.Slice.Continuation.Combined.Axial RegularCover
variable {l : ℕ+} {K : ℤ} {X₀ Y₀ Z : ℕ} {M : Shape}

def observed (l : ℕ+) (K : ℤ) : Family :=
  fun F n i j m => excess l K F n (dim m i j)

lemma observed_eq (l : ℕ+) (K : ℤ) (F : ℝ) (n i j m : ℕ) (v : 0 < m) :
    observed l K F n i j m =
      normalized (F*l.val^n) K (bulkPrice (ObservationGrid.bare K (F*l.val^n)))
        (dim (m*l.val^n) ((Bridge.Chart.length i).val*l.val^n)
          ((Bridge.Chart.length j).val*l.val^n)) := by
  have t : inputGrid l n (dim m i j) = dim (m*l.val^n) ((Bridge.Chart.length i).val*l.val^n)
      ((Bridge.Chart.length j).val*l.val^n) := by
    funext z
    apply PNat.eq
    rw [input_size,mul_comm]
    fin_cases z
    · exact (length_val (by positivity)).symm
    · exact (length_val (by positivity)).symm
    · change (Bridge.Chart.length m).val*l.val^n = (Bridge.Chart.length _).val
      rw [length_val v,length_val (by positivity)]
  rw [← t]
  rfl

lemma observed_axis (l : ℕ+) (K : ℤ) (v : 0 < F) (n i j : ℕ) :
    AxisTrace (observed l K F n i j) := by
  have h := wilson (by positivity : 0 ≤ F*l.val^n) K (bulkPrice (ObservationGrid.bare K (F*l.val^n)))
    ((Bridge.Chart.length i).val*l.val^n) ((Bridge.Chart.length j).val*l.val^n)
    (by positivity : 0 < l.val^n)
  exact h.eq fun m p => (observed_eq _ _ _ _ _ _ m p).symm

lemma observed_cycle (l : ℕ+) (K : ℤ) (v : 0 < F) (n i j m : ℕ)
    (a : 0 < i) (b : 0 < j) (c : 0 < m) :
    observed l K F n i j m = observed l K F n m i j := by
  rw [observed_eq _ _ _ _ _ _ _ c,observed_eq _ _ _ _ _ _ _ b,
    length_val a,length_val b,length_val c]
  exact rearrange (by positivity) _ _ _ _ _

end
end YMCS.Torus.ShortTrace

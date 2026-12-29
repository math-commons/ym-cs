import ShortPanel
set_option autoImplicit false
open Finset Filter Real
open scoped Topology Classical
namespace YMCS.Torus.ShortTrace
noncomputable section
variable {n m q u k i j : ℕ} {x : ℝ} {f : ℕ → ℝ}

variable {ι : Type*} {G : Filter ι} {z : ι → ℕ → ℝ}

open Bridge.Chart
open Vacuum.Forest (count)
open Vacuum.Slice.Continuation (inputGrid)
open Vacuum.Slice.Continuation.Combined.Axial ( input_count input_size)
variable {l : ℕ+} {B V : ℝ} {β c : ι → ℝ} {K : ℤ}
  {M : Shape} {D : ι → ℕ} {h : ℕ} {w : ι → Shape → ℝ}

/-- The two spatial sides are multiplied by b and the time side by a. -/
def box (M : Shape) (a b : ℕ) : Shape :=
  dim (a*(M 2).val) (b*(M 0).val) (b*(M 1).val)

lemma box_count {a b : ℕ} (M : Shape) (u : 0 < a) (v : 0 < b) :
    count (box M a b) = a*(b:ℝ)^2 * count M := by
  rw [count_three,count_three]
  change ((Bridge.Chart.length (a*(M 2).val)).val:ℝ) *
    (Bridge.Chart.length (b*(M 0).val)).val * (Bridge.Chart.length (b*(M 1).val)).val = _
  rw [length_val (by positivity),length_val (by positivity),length_val (by positivity)]
  push_cast
  ring

lemma box_same (M : Shape) (l : ℕ+) (n : ℕ) :
    box M (l.val^n) (l.val^n) = inputGrid l n M := by
  funext i
  apply PNat.eq
  rw [input_size]
  fin_cases i <;> exact length_val (by positivity)

lemma box_scale {a b : ℕ} (M : Shape) (l : ℕ+) (n : ℕ) (x : 0 < a) (y : 0 < b) :
    inputGrid l n (box M a b) = box M (l.val^n*a) (l.val^n*b) := by
  funext i
  apply PNat.eq
  rw [input_size]
  have f (t : ℕ) (s : ℕ+) (ht : 0 < t) :
      l.val^n * (Bridge.Chart.length (t*s.val)).val =
        (Bridge.Chart.length (l.val^n*t*s.val)).val := by
    rw [length_val (by positivity),length_val (by positivity),mul_assoc]
  fin_cases i
  · exact f b _ y
  · exact f b _ y
  · exact f a _ x

lemma panel {g : Shape → ℝ} (p : Vertical g) (M : Shape) {a b : ℕ}
    (x : 0 < a) :
    AxisTrace (fun t => g (box M (a*t) b)) := by
  unfold box
  simp_rw [mul_comm a _,mul_assoc]
  exact p _ _ (by positivity)

end
end YMCS.Torus.ShortTrace

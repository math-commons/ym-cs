import CellTurns
import StripBoxBound
set_option autoImplicit false
open MeasureTheory Finset Matrix
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus
noncomputable section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {K L : X → X → ℂ}

namespace Bridge
open scoped ComplexOrder MatrixOrder
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]

namespace Chart
open Strip
variable {r j k : ℕ} {d e : Axis}

open Vacuum.Forest.Coupling Vacuum.Comparison
variable {β : ℝ} {K : ℤ} {s a b : ℕ} {f : Probe}


open YMCS.StripPrice.Cut

def units (r n : ℕ) : ℝ := n / ((r+1:ℕ):ℝ)
def ticks (r : ℕ) (t : ℝ) := ⌊t*((r+1:ℕ):ℝ)⌋₊
def span (r i : ℕ) := 2*i*(r+1)

lemma clocked (r s : ℕ) : units r s * ((r+1:ℕ):ℝ) = s :=
  div_mul_cancel₀ _ (by positivity)

lemma ticks_units (r s : ℕ) : ticks r (units r s) = s := by
  rw [ticks,clocked,Nat.floor_natCast]

lemma ticks_one (r : ℕ) : ticks r 1 = r+1 := by
  rw [ticks,one_mul,Nat.floor_natCast]
lemma ticks_two (r : ℕ) : ticks r 2 = 2*(r+1) := by
  rw [ticks,← Nat.cast_ofNat (R := ℝ) (n := 2),← Nat.cast_mul,Nat.floor_natCast]

lemma units_span (r i : ℕ) : units r (span r i) = side i := by
  unfold units span side
  rw [Nat.cast_mul,mul_div_cancel_right₀ _ (by positivity)]
  push_cast
  rfl

lemma units_mono (h : s ≤ a) (r : ℕ) : units r s ≤ units r a :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)
lemma units_hi (h : 2*(r+1) ≤ s) : 2 ≤ units r s := by
  rw [units,le_div_iff₀ (by positivity)]
  exact_mod_cast h

lemma units_mesh (h : 2*(r+1) ≤ s) : Mesh (r+1) (units r s) :=
  ⟨(by norm_num : (1:ℝ) ≤ 2).trans (units_hi h),s,clocked _ _⟩

lemma gap (h : 2*(r+1) ≤ s) :
    (units r s - 1)*((r+1:ℕ):ℝ) = ↑(s-(r+1)) := by
  rw [sub_mul,one_mul,clocked,Nat.cast_sub (by omega)]

end Chart

end Bridge

end
end YMCS.Torus

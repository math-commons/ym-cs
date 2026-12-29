import ShortAll
import PeriodBound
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

open Vacuum.Slice.Continuation.Combined.Axial (input_full input_half input_ratio doubled halved)
variable {U : ι → Shape} {P : Axis → ℝ}

def unitValue (n : ℕ) (f : Shape → ℝ) (M : Shape) :=
  (n:ℝ)^3 * (f M / count M)

def spread (l : ℕ+) (e : ℕ) (f : Shape → ℝ) :=
  2*f (inputGrid l e (halved 1)) - f (inputGrid l e (doubled 1))

lemma spread_eq (l : ℕ+) (e : ℕ) (β c : ℝ) (K : ℤ) :
    spread l e (normalized β K c) =
      2*log (Z (inputGrid l e (halved 1)) β K).re -
        log (Z (inputGrid l e (doubled 1)) β K).re := by
  rw [spread,normalized,normalized,input_ratio l e 1]
  ring

lemma unit_eq (n : ℕ) (β c : ℝ) (K : ℤ) (M : Shape) :
    unitValue n (normalized β K c) M =
      unitP n (fun M => (Z M β K).re) M - (n:ℝ)^3 * c := by
  rw [unitValue,unitP,normalized,sub_div,mul_div_cancel_left₀ _ (Vacuum.Forest.count_pos M).ne',
    mul_sub]

lemma apply_spread {β δ : ℝ} {N : Shape}
    (b : 0 ≤ β) (K : ℤ) (c : ℝ) (v : 0 ≤ δ) (s : Between (l.val^n) δ M N) :
    |unitValue (l.val^n) (normalized β K c) M - unitValue (l.val^n) (normalized β K c) N| ≤
      3*δ * spread l n (normalized β K c) := by
  have x := input_full l 1 n
  have y := input_half l 1 n
  simp only [show (1:ℕ+).val = 1 from rfl,mul_one] at x y
  rw [unit_eq,unit_eq,sub_sub_sub_cancel_right,spread_eq]
  exact (signed_heat_limit b K).modulus (by positivity) x y v s

end
end YMCS.Torus.ShortTrace

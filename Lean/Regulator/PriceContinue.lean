import PriceExtend
import PriceCycle
set_option autoImplicit false
open Real Finset Filter
open scoped Topology Classical
namespace YMCS.Torus.ObservationGrid
noncomputable section
open Refinements
variable {l : ℕ+} {R g b s : ℝ} {k : ℤ} {L : Period}

open Bridge.Chart ShortTrace
variable {a : ℕ → ℝ} {w : ℕ → ℝ} {f h : Period → ℝ} {x y t : ℝ} {m : ℕ}

def SmallAgree (R : ℝ) (f h : Period → ℝ) :=
  ∀ L ∈ sizes, (∀ j, L j < R) → f L = h L

lemma under (a : t < R) (b : x < R) (c : y < R) : ∀ j, cell t x y j < R := by
  intro j
  fin_cases j
  · exact b
  · exact c
  · exact a

theorem SmallAgree.global (s : SmallAgree R f h) (r : 0 < R)
    (a : Spectrum f) (b : Spectrum h) (u : Cycles f) (v : Cycles h) : Set.EqOn f h sizes := by
  have e (x y : ℝ) (p : 0 < x) (q : 0 < y) (j : x < R) (m : y < R) :=
    along_axis a b p q r fun t z w => s _ (cell_live z p q) (under w j m)
  have i (x y : ℝ) (p : 0 < x) (q : 0 < y) (j : x < R) :
      ∀ t, 0 < t → f (cell t x y) = h (cell t x y) := by
    apply along_axis a b p q r
    intro t z w
    rw [u _ _ _ z p q,v _ _ _ z p q]
    exact e t x z p w j y q
  have k (x y : ℝ) (p : 0 < x) (q : 0 < y) :
      ∀ t, 0 < t → f (cell t x y) = h (cell t x y) := by
    apply along_axis a b p q r
    intro t z w
    rw [u _ _ _ z p q,v _ _ _ z p q]
    exact i t x z p w y q
  intro L g
  have z : cell (L 2) (L 0) (L 1) = L := by funext j; fin_cases j <;> rfl
  simpa only [z] using k _ _ (g 0) (g 1) _ (g 2)

end
end YMCS.Torus.ObservationGrid

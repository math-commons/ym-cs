import PureTorus
set_option autoImplicit false
open Real Finset Filter
open scoped Topology Classical
namespace YMCS.Torus.ObservationGrid
noncomputable section
open Refinements
variable {l : ℕ+} {R g b s : ℝ} {k : ℤ} {L : Period}

def depth (b s : ℝ) (r : Mesh R) := ⌊(-log r.a-s)/b + 1/2⌋₊
def scale (b s : ℝ) (r : Mesh R) := -log r.a-depth b s r*b
def path (R b : ℝ) (L : Period) (s : ℝ) :=
  ray (thermalNode (R := R)) b 0 L s

lemma nearby (h : 0 < b) (n : ℕ) {y : ℝ} (hy : dist y s < b/2)
    (r : Mesh R) (e : Phase thermalNode b 0 y n r) :
    depth b s r = n ∧ scale b s r = y := by
  have z : -log r.a = y+n*b := by
    rcases e with e|e
    · exact e
    · simpa only [add_zero,thermalNode] using e
  rw [Real.dist_eq,abs_lt] at hy
  have i : depth b s r = n := by
    rw [depth,Nat.floor_eq_iff (by
      rw [z]
      have v := (le_div_iff₀ h).mpr (show -(1/2:ℝ)*b ≤ y+n*b-s by
        linarith only [hy,mul_nonneg (Nat.cast_nonneg (α := ℝ) n) h.le])
      linarith only [v]),z]
    constructor
    · rw [← sub_le_iff_le_add,le_div_iff₀ h]
      linarith
    rw [← lt_sub_iff_add_lt,div_lt_iff₀ h]
    linarith
  exact ⟨i,by rw [scale,i,z,add_sub_cancel_right]⟩

end
end YMCS.Torus.ObservationGrid

import GaugePolar
set_option autoImplicit false
open Finset Filter Matrix
open scoped Topology Classical Matrix.Norms.L2Operator
namespace YMCS.Torus.GaugeCover
noncomputable section
open Vacuum Vacuum.Forest Vacuum.Slice Vacuum.Slice.Continuation
variable {M : Shape} {k h n : ℕ} {I J : Type} {s t u r δ ε : ℝ}

/-- Standard boxes have length 8h. The final box absorbs the
remainder, so there is no divisibility restriction on the torus. -/
def Base (h n z : ℕ) := 8*h ∣ z ∧ z + 8*h ≤ n
def width (h n z : ℕ) := if z + 16*h ≤ n then 8*h else n-z
def advance (h n z : ℕ) := if z + width h n z = n then 0 else z + width h n z

variable {z y w : ℕ}

lemma Base.bounds (b : Base h n z) (p : 0 < h) :
    8*h ≤ width h n z ∧ width h n z < 16*h ∧ z + width h n z ≤ n := by
  obtain ⟨_,_⟩ := b
  unfold width
  split <;> omega

lemma Base.next (b : Base h n z) (p : 0 < h) : Base h n (advance h n z) := by
  unfold advance
  obtain ⟨l,u⟩ := b
  unfold width
  split
  · rw [if_neg (by omega)]
    exact ⟨dvd_add l (dvd_refl _),by omega⟩
  · rw [if_pos (by omega)]
    exact ⟨dvd_zero _,by omega⟩

lemma Base.separate (b : Base h n z) (c : Base h n y) (p : z < y) :
    z + width h n z ≤ y := by
  have v := Nat.le_of_dvd (by omega : 0 < y-z) (Nat.dvd_sub c.1 b.1)
  have r := c.2
  rw [width,if_pos (by omega)]
  omega

lemma Base.unique (b : Base h n z) (c : Base h n y) (u : z ≤ w) (v : w < z+width h n z)
    (a : y ≤ w) (i : w < y+width h n y) : z = y := by
  rcases lt_trichotomy z y with e|e|e
  · have := b.separate c e; omega
  · exact e
  · have := c.separate b e; omega

lemma get_base (p : 0 < h) (m : 8*h ≤ n) (u : w < n) :
    ∃ z, Base h n z ∧ z ≤ w ∧ w < z+width h n z := by
  let y := 8*h * (w/(8*h))
  have a : w % (8*h) + y = w := Nat.mod_add_div _ _
  have b : w % (8*h) < 8*h := Nat.mod_lt _ (by omega)
  have d : 8*h ∣ y := dvd_mul_right _ _
  by_cases l : y + 8*h ≤ n
  · exact ⟨y,⟨d,l⟩,by omega,by unfold width; split <;> omega⟩
  have f := Nat.le_of_dvd (by omega : 0 < y) d
  exact ⟨y-8*h,⟨Nat.dvd_sub d (dvd_refl _),by omega⟩,by omega,
    by rw [width,if_neg (by omega)]; omega⟩

end
end YMCS.Torus.GaugeCover

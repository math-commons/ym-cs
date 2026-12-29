import EvenBareWindow
/-!
# Unconditional initial comparison on even boxes of polynomial volume
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut

open Torus MeasureTheory Filter Real
open scoped Topology ComplexOrder
variable {N : Shape}

open LocalDet Vacuum.Forest
namespace Positive
variable {β t r D : ℝ} {k : ℤ} {a : ℝ → ℝ}


def allowance (r : ℝ) := r/(8*coefficient)

theorem allowance_pos (hr : 0 < r) : 0 < allowance r :=
  div_pos hr (mul_pos (by norm_num) coefficient_pos)

theorem uniform {C : ℝ} (hc : 0 < C) (hr : 0 < r) :
    ∀ᶠ β : ℝ in atTop, ∀ (k : ℕ), Even k → (k:ℝ) ≤ allowance r * β →
      ∀ N : Shape, EvenBox N → (Fintype.card (Place N):ℝ) ≤ C * β^3 →
        ∀ S : Set (Field N), MeasurableSet S → small N r ⊆ S →
          ∀ y : ℝ, 0 ≤ y → y ≤ β*r/4 → Captured β k y S := by
  obtain ⟨D,p⟩ := prices (by norm_num : (0:ℝ) < 1)
  filter_upwards [eventually_ge_atTop 1,budget hr D,space hc hr] with β h u z
  rintro k ⟨q,rfl⟩ a N l v S s w y y₀ b
  rw [← two_mul]
  apply retained l p hr h (u q ?_) ?_ s w y₀ b
  · simp only [Nat.cast_add,allowance] at a
    linarith only [a,Nat.cast_nonneg (α:=ℝ) q]
  linarith only [v,z]

end Positive

#print axioms Positive.allowance_pos
#print axioms Positive.uniform

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut

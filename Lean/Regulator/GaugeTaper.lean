import GaugeStagger
set_option autoImplicit false
open Finset Filter Matrix
open scoped Topology Classical Matrix.Norms.L2Operator
namespace YMCS.Torus.GaugeCover
noncomputable section
open Vacuum Vacuum.Forest Vacuum.Slice Vacuum.Slice.Continuation
variable {M : Shape} {k h n : ℕ} {I J : Type} {s t u r δ ε : ℝ}

variable {j c : ℕ} {x : ZMod n}

/-- A ramp with a plateau of height h and zero at both seam sites. -/
def Loc.taper (a : Loc h n c x) := min h (min (a.e-c) (width h n a.z+c-1-a.e))

lemma Loc.cap (a : Loc h n c x) : a.taper ≤ h := min_le_left _ _

lemma Loc.join (a : Loc h n c x) (b : Loc h n c (x+1)) (p : 0 < h) :
    b.z = a.z ∧ b.e = a.e+1 ∧ a.taper ≤ b.taper+1 ∧ b.taper ≤ a.taper+1 ∨
    a.taper = 0 ∧ b.taper = 0 := by
  unfold taper
  rcases a.step b p with ⟨l,v⟩|⟨_,u,v⟩
  · left; rw [l,v]; omega
  · right; omega

lemma Loc.cover (a : Loc h n c x) (b : Loc h n j x) (p : 0 < h)
    (i : j + 2*h ≤ c) (u : c ≤ 6*h) : a.taper = h ∨ b.taper = h := by
  have t := a.hi
  have v := a.lo
  have y := b.lo
  have f := b.hi
  have r := a.base.bounds p
  have w := b.base.bounds p
  unfold taper
  rcases a.compare b p (by omega) u with ⟨l,d⟩|⟨_,d⟩
  · rw [l,d] at f ⊢; omega
  · omega

def stagger (h k : ℕ) := 2*h*k
lemma spacing {i : ℕ} (v : i < k) : stagger h i + 2*h ≤ stagger h k := by
  simpa only [Nat.mul_succ,stagger] using Nat.mul_le_mul_left (2*h) v

lemma top_shift (q : k < 4) : stagger h k ≤ 6*h := by
  have := Nat.mul_le_mul_left (2*h) (show k ≤ 3 by omega)
  unfold stagger
  omega

end
end YMCS.Torus.GaugeCover

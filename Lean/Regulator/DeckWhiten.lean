import DeckAction
import DoubleOffset
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
open Colour Real Comparison
variable {M N : Shape} {F : Field M → ℝ} {B r C c d u D t : ℝ}
variable {W : Laws N} {X Y : Laws M}
variable {f : Test M} {S T A z R : ℝ}
open Prediction Cells Schur.Estimate LatticePaths
variable {l : ℕ+} {s ρ τ : ℝ} {k : ℤ} {n : ℕ}
variable {I J : Laws (fine l M)}
variable {H K γ : ℝ} {M' N' : Shape} {W' : Laws N'} {X' Y' : Laws M'}

open scoped Matrix.Norms.L2Operator
open WilsonFree
namespace Repeated
variable {ε : ℝ} {U : Field M} {V : Field N} {x : Site M} {y : Site N} {m : ℕ}

open YMCS.HighForm


variable (a : Double M N) (p : Slice.Free l N ≃ Slice.Free l M × Bool)
  (hp : ∀ i, (p i).1 = a.slot i)
  {A : Field (fine l M) → ℝ} {D : Field (fine l N) → ℝ}
  {U₀ : Field (fine l M)} {V₀ : Field M}
  (inc : ∀ᶠ x in 𝓝 (0 : Space2 l M),
      D ((a.finer l).copy (Slice.displace l M U₀ x.ofLp)) =
        2*A (Slice.displace l M U₀ x.ofLp))
  (deck : ∀ᶠ y in 𝓝 (0 : Space2 l N),
    Slice.bare l N τ D (a.copy V₀) ((a.finer l).copy U₀) (exchange p y) =
    Slice.bare l N τ D (a.copy V₀) ((a.finer l).copy U₀) y)



include hp in
def Double.freeTurn : Slice.Free l N ≃ Slice.Free l N where
  toFun := flip p
  invFun := flip p
  left_inv := (a.twins p hp).twice
  right_inv := (a.twins p hp).twice

include hp in
lemma Double.turn_isometry (x y : Space2 l N) :
    inner ℝ (exchange p x) (exchange p y) = inner ℝ x y := by
  rw [PiLp.inner_apply,PiLp.inner_apply]
  exact (a.freeTurn p hp).sum_comp fun i => inner ℝ (x i) (y i)

variable (Q : Form (Slice.bare l N τ D (a.copy V₀) ((a.finer l).copy U₀)))
include hp deck in
lemma Double.commute (x : Space2 l N) : Q.op (exchange p x) = exchange p (Q.op x) := by
  have h := restricted Q.second Q.second 1 (L := exchange p) (by simpa using deck)
  have k (y : Space2 l N) :
      inner ℝ (Q.op (exchange p x)) (exchange p y) =
      inner ℝ (exchange p (Q.op x)) (exchange p y) := by
    rw [a.turn_isometry p hp]
    have u := h (x+y)
    rw [map_add,expand Q.symm,expand Q.symm,h x,h y] at u
    linarith only [u]
  have l (z : Space2 l N) : exchange p (exchange p z) = z := by
    apply PiLp.ext
    intro i
    exact congrArg z.ofLp ((a.twins p hp).twice i)
  apply sub_eq_zero.mp
  apply inner_self_eq_zero (𝕜 := ℝ) |>.mp
  let z := Q.op (exchange p x)-exchange p (Q.op x)
  have w := k (exchange p z)
  rw [l] at w
  rw [inner_sub_left]
  exact sub_eq_zero.mpr w

include hp deck in
theorem Double.turn_offset (t : ℝ) (x : Modes l N) :
    Slice.offset Q t (x ∘ flip p) = exchange p (Slice.offset Q t x) := by
  rw [Slice.offset,Slice.offset,map_smul]
  exact congrArg (t • ·) (functions Q.symm Q.symm (fun r => (Real.sqrt r)⁻¹)
    (a.commute p hp deck Q) (WithLp.toLp 2 x))

include hp deck in
theorem Double.turn_displaced (t : ℝ) (x : Modes l N) :
    Comparison.displaced Q t (x ∘ flip p) = (a.finer l).roll (Comparison.displaced Q t x) := by
  rw [Comparison.displaced,Comparison.displaced,a.turn_offset p hp deck Q]
  simpa only [Double.roll_copy] using! a.roll_displace p hp
    ((a.finer l).copy U₀) (Slice.offset Q t x).ofLp

end Repeated

end
end YMCS.Torus.Vacuum.Forest

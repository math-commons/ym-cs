import LoopTimeTileLag
/-!
# A finite reflection test for the strict inequality in reviewer finding B-5

The hypothesis on the intermediate lag is an interacting input.
No spectral representation or limit interchange occurs here.
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Tile
variable (l : ℕ) {β : ℝ} {F : Plane.Links N → ℂ}
  (d : EvenBox N) (b : 1 ≤ β) (a : Continuous F)

-- Tile.lag_pair with unequal real coefficients in the same reflection test.
include d b a in
lemma referee_weighted (i j : ℕ) (hi : i+i ≤ (N 2).val) (hj : j+j ≤ (N 2).val) (ρ : ℝ) :
    2 * ρ * lag β l F (i+j) ≤ ρ^2 * lag β l F (i+i) + lag β l F (j+j) := by
  obtain ⟨n,e⟩ := d 2
  let K := ![i,j]
  let f (x : Fin 2) (U : Field N) := F (slice (K x) U)
  have y (x : Fin 2) : K x + K x ≤ (N 2).val := by fin_cases x;exact hi;exact hj
  have z (x : Fin 2) : Early (N:=N) (K x) := by
    unfold Early
    rw [ZMod.val_natCast_of_lt (by have := y x;have := (N 2).pos;omega)]
    exact y x
  have p := Bar.plain (l:=l) (origin e) d b f (fun _ => a.comp (slice_cont _))
    (fun x X U V => congrArg F (slice_near e _ (z x) X U V))
  have h := InfiniteBox.two_scalars _ p ρ 1
  simp only [f,slice_mirror,lag_shift l a,K,Matrix.cons_val_zero,
    Matrix.cons_val_one,add_comm j i] at h
  linarith only [h]

/- A lower signal at an odd multiple of the stride forces a lower bound at a
later even multiple. The early upper bound stays away from coincidence. -/
include d b a in
theorem referee_strict {r m n : ℕ} {B ρ : ℝ}
    (range : 2*(n+1)*r ≤ (N 2).val) (le : m+1 ≤ n)
    (pos : 0 < ρ) (small : ρ ≤ 1) (price : 0 < B)
    (early : lag β l F (2*r) ≤ B)
    (signal : B*ρ^m < lag β l F ((2*m+3)*r)) :
    B*ρ^n < lag β l F (2*(n+1)*r) := by
  let f := fun k : ℕ => lag β l F (2*(k+1)*r)
  have fits (k : ℕ) (u : k ≤ n) : (k+1)*r + (k+1)*r ≤ (N 2).val := by
    rw [← two_mul,← mul_assoc]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.succ_le_succ u))).trans range
  have recu (k : ℕ) (u : k+2 ≤ n) :
      2 * ρ * f (k+1) ≤ ρ^2 * f k + f (k+2) := by
    have h := referee_weighted l d b a _ _ (fits k (by omega)) (fits (k+2) u) ρ
    unfold f
    rw [show 2*(k+1+1)*r = (k+1)*r + (k+2+1)*r by ring,
        show 2*(k+1)*r = (k+1)*r + (k+1)*r by ring,
        show 2*(k+2+1)*r = (k+2+1)*r + (k+2+1)*r by ring]
    exact h
  by_contra! low
  have first : f 0 ≤ B := by simpa [f] using early
  have all := weighted_maximum f pos first (show f n ≤ B*ρ^n from low) recu
  have mix := lag_pair l d b a _ _ (fits m (by omega)) (fits (m+1) le)
  have middle : 2*lag β l F ((2*m+3)*r) ≤ f m + f (m+1) := by
    unfold f
    rw [show (2*m+3)*r = (m+1)*r + (m+1+1)*r by ring,
        show 2*(m+1)*r = (m+1)*r + (m+1)*r by ring,
        show 2*(m+1+1)*r = (m+1+1)*r + (m+1+1)*r by ring]
    exact mix
  have mono : B*ρ^(m+1) ≤ B*ρ^m := by
    rw [pow_succ,← mul_assoc]
    exact mul_le_of_le_one_right (by positivity) small
  linarith only [signal,middle,all m (by omega),all (m+1) le,mono]

#print axioms referee_weighted
#print axioms referee_strict
end Tile
end YMCS.Torus.WilsonLoop.Time

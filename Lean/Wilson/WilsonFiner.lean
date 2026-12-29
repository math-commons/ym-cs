import WilsonRidgeOS
/-!
# All-depth shape and period checks for fixed physical squares
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Profile
open LatticePaths Vacuum
open YMCS.Marked.FiniteLevel.FiveBox SiteCut
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
variable {N M : Shape} {n a : ℕ} {β : ℝ} {k : ℕ}

open Forest.Fold (roomier)
variable {θ t s : ℝ} {l : ℕ+} {h j : ℕ}


lemma even_finer (e : EvenBox M) (n : ℕ) (l : ℕ+) : EvenBox (lattice l M n) := by
  intro z
  obtain ⟨a,b⟩ := e z
  refine ⟨(a+2)*l.val^n - 2,?_⟩
  rw [lattice_length,b,endIndex,endIndex]
  have w : 2 ≤ (a+2)*l.val^n := (show 2 ≤ a+2 by omega).trans
    (le_mul_of_one_le_right (Nat.zero_le _) (show 0 < l.val^n by positivity))
  have u : (a+2+1+a+1)*l.val^n = 2*((a+2)*l.val^n) := by ring
  omega

def levelβ (l : ℕ+) (β : ℝ) (n : ℕ) := β * l.val ^ n

lemma levelβ_ge (b : 1 ≤ β) (n : ℕ) (l : ℕ+) : 1 ≤ levelβ l β n :=
  one_le_mul_of_one_le_of_one_le b (one_le_pow₀ (by exact_mod_cast l.pos))

lemma span_grows (d : 2 ≤ l.val) (M : Shape) :
    Tendsto (span (lattice l M)) atTop atTop := by
  have u := tendsto_pow_atTop_atTop_of_one_lt (show 1 < l.val from d)
  refine tendsto_atTop_mono (fun n => ?_) u
  rw [span,lattice_length]
  exact le_mul_of_one_le_left (Nat.zero_le _) (M 2).pos

lemma side_fits (w : roomier M (2*h)) (u : sideRatio l h n a ≤ 1) (q : 0 < h) (z : Axis) :
    2*a ≤ (lattice l M n z).val := by
  have b := w z
  have r : (a:ℝ) ≤ h * (l.val:ℝ)^n := (div_le_one (by positivity)).mp u
  have t : a ≤ h * l.val^n := by exact_mod_cast r
  rw [lattice_length]
  exact (Nat.mul_le_mul_left _ t).trans (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (show 2*h ≤ (M z).val by omega))

#print axioms even_finer
#print axioms levelβ_ge
#print axioms span_grows
#print axioms side_fits
end YMCS.Torus.WilsonLoop.Profile

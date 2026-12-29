import WilsonRidgeRP
/-!
# The intrinsic profile is real and bounded below by the disconnected value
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

open Time
open scoped ComplexOrder
variable (C : Spatial N) (e : EvenBox N) (f : 1 ≤ β)


def normAt (β : ℝ) (k : ℕ) (C : Spatial N) (u : ℤ) :=
  (ridge β k C u).re / ‖shapeMean β k C.toContour‖ ^ 2

include e f in
lemma mean_square :
    shapeMean β k C.toContour ^ 2 = (↑(‖shapeMean β k C.toContour‖ ^ 2):ℂ) := by
  rw [sq,← Complex.normSq_eq_norm_sq,← Complex.mul_conj,mean_real C e f]

include e f in
theorem normAt_eq {u : ℤ} (a : 0 ≤ u) (b : u < (N 2).val) :
    normalized β k C u = (normAt β k C u : ℂ) := by
  have g := (ridge_lower (k:=k) C e f a b).1
  have z : ↑(ridge β k C u).re = ridge β k C u := by
    apply Complex.ext
    · simp
    simpa using (Complex.nonneg_iff.mp g).2
  rw [normalized,mean_square C e f,normAt,Complex.ofReal_div,z]

include e f in
theorem normAt_floor (nz : shapeMean β k C.toContour ≠ 0) {u : ℤ}
    (a : 0 ≤ u) (b : u < (N 2).val) : 1 ≤ normAt β k C u :=
  (one_le_div (by positivity)).mpr (ridge_lower C e f a b).2

include e f in
theorem normalized_lower (nz : shapeMean β k C.toContour ≠ 0) {u : ℤ}
    (a : 0 ≤ u) (b : u < (N 2).val) :
    1 ≤ normalized β k C u := by
  rw [normAt_eq C e f a b]
  exact_mod_cast normAt_floor C e f nz a b

#print axioms mean_square
#print axioms normAt_eq
#print axioms normAt_floor
#print axioms normalized_lower
end YMCS.Torus.WilsonLoop.Profile

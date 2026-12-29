import CloverShellLocalFee
/-! Arbitrary integration regions and arbitrary finite windows, with a separate overlap count and local determinant price. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Vacuum.Forest
variable {f h D : Field N → ℂ} {S T : Set (Site N)} {B C : ℝ}
variable {u v x : Site N} {L : Period} {o : Mesh 1}
variable {A D₀ : Finset (Site N)}
variable {P Q W J : Finset (Site N)} {z : Site N} {m d : ℕ}

def priceAt (A W Q : Finset (Site N)) (β : ℝ) (k : ℤ) :=
  localFee A W Q β k * (collisions W Q).card / A.card

lemma priceAt_nn (A W Q : Finset (Site N)) (β : ℝ) (k : ℤ) :
    0 ≤ priceAt A W Q β k :=
  div_nonneg (mul_nonneg (fee_nn _ _ _ _ _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

def patchCost (A W P : Finset (Site N)) (β : ℝ) (k : ℤ) :=
  priceAt A W (P ∪ wings W) β k

def residue (W : Finset (Site N)) (β : ℝ) (k : ℤ) (f : Field N → ℂ) :=
  expectation β k f - expectation β k (relax W β f)

theorem price_bound (g : 0 ≤ β) (k : ℤ) (c : Projects W β f h)
    (w : A.Nonempty) (d : confined Q (fun U => f U-h U)) :
    ‖expectation β k f - expectation β k h‖^2 ≤
      priceAt A W Q β k * (power β f - power β h) := by
  have a : (0:ℝ) < A.card := by exact_mod_cast card_pos.mpr w
  rw [priceAt,div_mul_eq_mul_div,mul_assoc]
  exact (le_div_iff₀' a).mpr (local_window g k c w d)

theorem patch_bound (g : 0 ≤ β) (k : ℤ) (b : Continuous f) (w : A.Nonempty)
    (W : Finset (Site N)) (d : confined P f) (z : power β f ≤ C) :
    ‖residue W β k f‖^2 ≤ patchCost A W P β k * C :=
  (price_bound g k (projects_relax W β b) w (confined_delta d β W)).trans
    (mul_le_mul_of_nonneg_left ((sub_le_self _ (power_nn _ _)).trans z) (priceAt_nn _ _ _ _ _))

end YMCS.Marked.Shell
end

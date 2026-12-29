import EvenBareTail
/-!
# The even-level absolute law and restriction to any measurable cap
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


def mass (β : ℝ) (k : ℤ) (S : Set (Field N)) :=
  ∫ U in S, ‖density β k U‖ ∂prior N

def cut (β : ℝ) (k : ℤ) (S : Set (Field N)) :=
  ∫ U in S, density β k U ∂prior N

theorem even_norm (q : ℕ) (β : ℝ) (U : Field N) :
    ‖density β (↑(2*q:ℕ)) U‖ = paired β (q:ℤ) U := by
  rw [density,norm_mul,Complex.norm_real,Real.norm_of_nonneg (gauge_pos β U).le,paired]
  simp only [determinant,Int.natCast_nonneg,not_lt.mpr,↓reduceIte,Int.natAbs_natCast,norm_pow]
  rw [Nat.mul_comm 2,pow_mul]

theorem split {S : Set (Field N)} (s : MeasurableSet S) :
    mass β k S + mass β k Sᶜ = mass β k (Set.univ : Set (Field N)) := by
  unfold mass
  rw [integral_add_compl s (density_integrable β k).norm,setIntegral_univ]

theorem deleted {S : Set (Field N)} (s : MeasurableSet S) :
    ‖Z N β k - cut β k S‖ ≤ mass β k Sᶜ := by
  unfold Z cut mass
  rw [← integral_add_compl s (density_integrable β k),add_sub_cancel_left]
  exact norm_integral_le_integral_norm _

theorem arbitrary (l : EvenBox N) (p : Prices 1 D) (hr : 0 < r) (b : 1 ≤ β)
    (t₀ : t ≤ β*r) {q : ℕ}
    (u : 2*(overhead q+Mirror.bill q D β) ≤ β*r-t)
    {S : Set (Field N)} (h : small N r ⊆ S) :
    mass β (↑(2*q:ℕ)) Sᶜ ≤
      (Fintype.card (Place N):ℝ)*exp (-t) * mass β (↑(2*q:ℕ)) (Set.univ : Set (Field N)) := by
  unfold mass
  simp_rw [even_norm,setIntegral_univ]
  refine le_trans ?_ (tail l p hr b t₀ u)
  exact setIntegral_mono_set (paired_integrable β q).integrableOn
    (ae_of_all _ (paired_nonneg _ _)) (Filter.Eventually.of_forall (Set.compl_subset_compl.mpr h))

end Positive

#print axioms Positive.even_norm
#print axioms Positive.split
#print axioms Positive.deleted
#print axioms Positive.arbitrary

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut

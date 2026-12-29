import OrbitLaws
import Mathlib.Algebra.MvPolynomial.Funext

namespace YMCS.Ward
open Finset Metric
open SpatialCost AbsoluteSeries RowSubstitution AbsoluteComposition
open scoped Classical
noncomputable section

namespace Scalar
variable {X J R S : Type*} [CommRing R] [CommRing S]
    [Fintype X] (F : Series X)

def const (J : Type*) : ℂ →+* Series J where
  toFun z := atom 0 z
  map_zero' := by rw [atom,AddMonoidAlgebra.single_zero,UniformSpace.Completion.coe_zero]
  map_add' _ _ := atom_add _ _ _
  map_one' := by rw [atom,← AddMonoidAlgebra.one_def,UniformSpace.Completion.coe_one]
  map_mul' _ _ := by rw [atom_mul,add_zero]

def pool (X : Type*) [Fintype X] (n : ℕ) : Finset (X →₀ ℕ) :=
  univ.image (fun u : X → Fin (n+1) => Finsupp.equivFunOnFinite.symm (fun i => (u i).val))

lemma contains (m : X →₀ ℕ) : m ∈ pool X (slots m).card := by
  have h (i : X) : m i < (slots m).card+1 := by
    apply Nat.lt_succ_of_le
    rw [slots,card_sigma]
    simp only [card_range]
    by_cases hi : i ∈ m.support
    · exact single_le_sum (fun j _ => Nat.zero_le (m j)) hi
    · rw [Finsupp.notMem_support_iff.mp hi]; exact Nat.zero_le _
  exact mem_image.mpr ⟨(fun i => ⟨m i,h i⟩),mem_univ _,Finsupp.ext fun _ => rfl⟩

def form (n : ℕ) (c : ℂ →+* R) (U : X → R) :=
  ∑ m ∈ pool X n, if (slots m).card = n then
    c (entry m F) * ∏ z ∈ slots m, U z.1 else 0

theorem change (n : ℕ) (c : ℂ →+* R) (U : X → R)
    (f : R →+* S) (d : ℂ →+* S) (V : X → S)
    (hc : ∀ z, f (c z) = d z) (hv : ∀ x, f (U x) = V x) :
    f (form F n c U) = form F n d V := by
  simp only [form,map_sum,apply_ite f,map_mul,map_zero,map_prod,hc,hv]

theorem equals (n : ℕ) (U : X → Series J) :
    form F n (const J) U = jet F U n := by
  symm
  rw [jet,tsum_eq_sum (s := pool X n)]
  · rfl
  · intro m hm
    rw [homogeneous,if_neg]
    exact fun h => hm (h ▸ contains m)

end Scalar

end
end YMCS.Ward

import PrimeFormal

/-!
# Reduction modulo a prime larger than the number of summands retains every multiplicity
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology Classical
namespace YMCS.Five.Exterior.PrimeTrace
variable {R S : Type} [CommRing R] [CommRing S] {P Q : ℕ → R}
variable {m n j p k d r s : ℕ}

open scoped NNReal
variable {M N : MonoidAlgebra ℤ ℝ≥0} {a : ℕ → ℕ}
variable {A B : ℕ → Fin d → ℝ≥0} {u v : Fin d → ℝ≥0}

lemma char_monoid (p : ℕ) : CharP (MonoidAlgebra (ZMod p) ℝ≥0) p := by
  constructor
  intro n
  rw [← MonoidAlgebra.coeff_injective.eq_iff,MonoidAlgebra.coeff_natCast,
    MonoidAlgebra.coeff_zero,Finsupp.single_eq_zero,CharP.cast_eq_zero_iff (ZMod p) p]

lemma multiplicity (R : Type) [CommRing R] (u : Fin d → ℝ≥0) (x : ℝ≥0) :
    (elements R u).coeff x = (↑(univ.filter (fun i => u i = x)).card:R) := by
  simp only [elements,MonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply,MonoidAlgebra.of_apply,
    MonoidAlgebra.coeff_single,Finsupp.single_apply,Finset.sum_boole]

lemma unchanged (b : d < p) (e : elements (ZMod p) u = elements (ZMod p) v) :
    elements ℤ u = elements ℤ v := by
  have t (u : Fin d → ℝ≥0) (x : ℝ≥0) :
      (univ.filter fun i => u i = x).card < p :=
    (card_filter_le _ _).trans_lt (by simpa using b)
  apply MonoidAlgebra.ext
  ext x
  rw [multiplicity,multiplicity]
  have y := congrArg (fun M : MonoidAlgebra (ZMod p) ℝ≥0 => (M.coeff x).val) e
  rw [multiplicity,multiplicity,ZMod.val_natCast_of_lt (t u x),
    ZMod.val_natCast_of_lt (t v x)] at y
  exact congrArg Nat.cast y

def reduce (p : ℕ) := MonoidAlgebra.mapRingHom ℝ≥0 (Int.castRingHom (ZMod p))

lemma reduce_list (p : ℕ) (u : Fin d → ℝ≥0) :
    reduce p (elements ℤ u) = elements (ZMod p) u := by
  simp only [elements,reduce,map_sum,MonoidAlgebra.of_apply,
    MonoidAlgebra.mapRingHom_single,map_one]

lemma pow_list (h : p.Prime) (u : Fin d → ℝ≥0) :
    (elements (ZMod p) u)^p = elements (ZMod p) (fun i => u i ^ p) := by
  haveI := char_monoid p
  haveI : ExpChar (MonoidAlgebra (ZMod p) ℝ≥0) p := .prime h
  simp only [elements,sum_pow_char p,map_pow]

#print axioms char_monoid
#print axioms multiplicity
#print axioms unchanged
#print axioms reduce_list
#print axioms pow_list

end YMCS.Five.Exterior.PrimeTrace

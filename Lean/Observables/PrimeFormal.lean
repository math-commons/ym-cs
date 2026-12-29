import PrimeDetect

/-!
# Lifting real power sum tables to the integral monoid ring of nonnegative bases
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

lemma detect (b : Tendsto a atTop atTop) (t : read 0 M = 0) (w : ∀ n, read (a n) M = 0) :
    M = 0 := by
  apply MonoidAlgebra.ext
  rw [MonoidAlgebra.coeff_zero,← Finsupp.support_eq_empty]
  by_contra e
  have h := Finset.nonempty_iff_ne_empty.mpr e
  have z := peak M.coeff.support (fun x => (M.coeff x:ℝ)) h b
    (by rwa [← read_sum]) (fun n => by rw [← read_sum,w])
  exact (Finsupp.mem_support_iff.mp (M.coeff.support.max'_mem h)) (by exact_mod_cast z)

def elements (R : Type) [CommRing R] (u : Fin d → ℝ≥0) : MonoidAlgebra R ℝ≥0 :=
  ∑ i, MonoidAlgebra.of R ℝ≥0 (u i)

def heat (u : Fin d → ℝ≥0) (n : ℕ) := ∑ i, (u i:ℝ)^n

lemma read_elements (u : Fin d → ℝ≥0) (n : ℕ) : read n (elements ℤ u) = heat u n := by
  rw [elements,map_sum,heat]
  exact sum_congr rfl fun i _ => MonoidAlgebra.lift_of (raised n) (u i)

lemma heat_zero (u : Fin d → ℝ≥0) : heat u 0 = d := by simp [heat]

theorem heat_unique (b : Tendsto a atTop atTop) (w : ∀ n, heat u (a n) = heat v (a n)) :
    heat u = heat v := by
  have y : elements ℤ u = elements ℤ v := sub_eq_zero.mp (detect b
    (by rw [map_sub,read_elements,read_elements,heat_zero,heat_zero,sub_self])
    (fun n => by rw [map_sub,read_elements,read_elements,w,sub_self]))
  funext i
  rw [← read_elements,← read_elements,y]

lemma heat_power (u : Fin d → ℝ≥0) (n j : ℕ) :
    heat (fun i => u i ^ n) j = heat u (n*j) := by
  simp [heat,pow_mul]

#print axioms detect
#print axioms read_elements
#print axioms heat_zero
#print axioms heat_unique
#print axioms heat_power

end YMCS.Five.Exterior.PrimeTrace

import PrimeFormula

/-!
# Detect finite signed spectra by any unbounded sequence of moments and total mass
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

def raised (n : ℕ) : ℝ≥0 →* ℝ :=
  ⟨⟨fun t => (t:ℝ)^n,by simp⟩,fun x y => by simp [mul_pow]⟩

def read (n : ℕ) : MonoidAlgebra ℤ ℝ≥0 →+* ℝ :=
  (MonoidAlgebra.lift ℤ ℝ ℝ≥0 (raised n)).toRingHom

lemma read_sum (M : MonoidAlgebra ℤ ℝ≥0) (n : ℕ) :
    read n M = ∑ x ∈ M.coeff.support, (M.coeff x:ℝ) * (x:ℝ)^n := by
  change MonoidAlgebra.lift ℤ ℝ ℝ≥0 (raised n) M = _
  rw [MonoidAlgebra.lift_apply,Finsupp.sum]
  exact sum_congr rfl fun x _ => by rw [zsmul_eq_mul]; rfl

lemma peak (S : Finset ℝ≥0) (c : ℝ≥0 → ℝ) (h : S.Nonempty)
    (b : Tendsto a atTop atTop)
    (t : ∑ x ∈ S, c x * (x:ℝ)^0 = 0)
    (w : ∀ n, ∑ x ∈ S, c x * (x:ℝ)^(a n) = 0) :
    c (S.max' h) = 0 := by
  let y := S.max' h
  have g : y ∈ S := S.max'_mem _
  have l (x : ℝ≥0) (e : x ∈ S.erase y) : (x:ℝ) < y :=
    NNReal.coe_lt_coe.mpr (lt_of_le_of_ne (S.le_max' _ (mem_of_mem_erase e))
      (ne_of_mem_erase e))
  by_cases p : (y:ℝ) = 0
  · have v : S.erase y = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x e =>
      (le_trans (le_of_eq p) x.prop).not_gt (l x e)
    rw [← Finset.sum_erase_add _ _ g,v,sum_empty,zero_add,pow_zero,mul_one] at t
    exact t
  have u : 0 < (y:ℝ) := lt_of_le_of_ne y.prop (Ne.symm p)
  have z : Tendsto (fun n => ∑ x ∈ S.erase y, c x * ((x:ℝ)/y)^(a n)) atTop (𝓝 0) := by
    have t' (x : ℝ≥0) (e : x ∈ S.erase y) :
        Tendsto (fun n => c x * ((x:ℝ)/y)^(a n)) atTop (𝓝 0) := by
      have v' :=
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg x.prop u.le)
          ((div_lt_one u).mpr (l x e))).comp b).const_mul (c x)
      rw [mul_zero] at v'
      exact v'
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum (S.erase y) t'
  have v : Tendsto (fun _ : ℕ => -c y) atTop (𝓝 0) := by
    refine z.congr fun n => ?_
    simp only [div_pow,← mul_div_assoc,← Finset.sum_div]
    rw [Finset.sum_erase_eq_sub g,w,zero_sub,neg_div,mul_div_cancel_right₀ _ (pow_ne_zero _ p)]
  exact neg_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds v)

#print axioms read_sum
#print axioms peak

end YMCS.Five.Exterior.PrimeTrace

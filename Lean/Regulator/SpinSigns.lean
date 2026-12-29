import SpinCover
import Mathlib.Tactic.Ring

/-!
# Spin extension along integral displacements

A coordinate of the common period is L, the corresponding lower period
is n. Euclidean division records the number of crossings including
negative displacements. The common cover has even degree in each axis.
-/

namespace YMCS.SpinSigns
noncomputable section

variable {R : Type*} [NormedCommRing R]

def χ (m : ℤ) : R := if Even m then 1 else -1

theorem add (m k : ℤ) : χ (R := R) (m+k) = χ m * χ k := by
  by_cases hm : Even m <;> by_cases hk : Even k <;>
    simp [χ,Int.even_add,hm,hk]

theorem unit [NormOneClass R] (k : ℤ) : ‖χ (R := R) k‖ = 1 := by
  unfold χ
  split <;> simp

def sign (n x : ℤ) : R := χ (x / n)

theorem shift {n : ℤ} (hn : 0 < n) (x k : ℤ) :
    sign (R := R) n (x+n*k) = sign n x * χ k := by
  unfold sign
  rw [Int.add_mul_ediv_left _ _ hn.ne', add]

theorem count {n : ℤ} (hn : 0 < n) (x u : ℤ) :
    sign (R := R) n (x+u) = sign n x * sign n (x%n+u) := by
  have eq : x+u = (x%n+u)+n*(x/n) := by
    linarith only [Int.emod_add_mul_ediv x n]
  rw [eq,shift hn,mul_comm]
  rfl

theorem period {n L : ℤ} (hn : 0 < n) (cover : 2*n ∣ L) (x : ℤ) :
    sign (R := R) n (x%L) = sign n x := by
  obtain ⟨k,hk⟩ := cover
  have eq : (x%L)+n*(2*(k*(x/L))) = x := by
    rw [show n*(2*(k*(x/L))) = L*(x/L) by rw [hk]; ring,Int.emod_add_mul_ediv]
  have h := shift (R := R) hn (x%L) (2*(k*(x/L)))
  rw [eq] at h
  simpa only [χ,if_pos (even_two_mul _),mul_one] using h.symm

theorem hop {n L : ℤ} (hn : 0 < n) (cover : 2*n ∣ L) (x u : ℤ) :
    (x+u)%L%n = (x%n+u)%n ∧
    sign (R := R) n ((x+u)%L) = sign n x * sign n (x%n+u) := by
  rw [period hn cover,count hn]
  rw [Int.emod_emod_of_dvd _ (dvd_trans (dvd_mul_left n 2) cover)]
  simp

theorem separation {n L x y : ℤ} (cover : n ∣ L)
    (same : x%n = y%n) (diff : x%L ≠ y%L) (k : ℤ) :
    n ≤ |x - y - L*k| := by
  have h : n ∣ x-y := Int.dvd_iff_emod_eq_zero.mpr
    (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp same)
  have nz : x - y - L*k ≠ 0 := by
    intro he
    exact diff (Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
      (Int.dvd_iff_emod_eq_zero.mp ⟨k,sub_eq_zero.mp he⟩))
  refine Int.le_of_dvd (abs_pos.mpr nz) ?_
  have hv := dvd_sub h (dvd_mul_of_dvd_left cover k)
  rcases le_total 0 (x-y-L*k) with u|u
  · rwa [abs_of_nonneg u]
  · rwa [abs_of_nonpos u, dvd_neg]

end
end YMCS.SpinSigns

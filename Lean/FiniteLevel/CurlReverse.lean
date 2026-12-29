import CurlOrigin
/-!
# Odd-mode cancellation and real inverse transform at every separation
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
open FiveBox
open FiveBox.Momentum (angle)
variable {N n i j m k : ℕ} {s : ℝ}

lemma reflected {A : Type} [AddCommMonoid A] (p : 0 < N) (f : ℕ → A) (h : f N = f 0) :
    ∑ k ∈ range N, f (N-k) = ∑ k ∈ range N, f k := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  have e := sum_range_reflect (fun k => f (k+1)) l
  rw [sum_range_succ',Nat.sub_zero,h,sum_range_succ']
  congr 1
  rw [← e]
  exact sum_congr rfl fun k v => congrArg f (by have := mem_range.mp v; omega)

lemma odd_zero (p : 0 < N) (f : ℕ → ℂ) (h : f 0 = 0)
    (r : ∀ k, k ≤ N → f (N-k) = -f k) : ∑ k ∈ range N, f k = 0 := by
  have e := reflected p f (by simpa [h] using r 0 (Nat.zero_le _))
  rw [sum_congr rfl (fun k v => r k (mem_range.mp v).le),sum_neg_distrib] at e
  linear_combination -e / 2

lemma omega_reverse (p : 0 < N) (q : k ≤ N) : omega N (N-k) = omega N k := by
  have v := phase_re N (N-k)
  rw [phase_reverse p q,Complex.conj_re,phase_re] at v
  linarith only [v]

lemma transform (p : 0 < N) (n : ℕ) (f : ℕ → ℝ) (r : ∀ k, k ≤ N → f (N-k) = f k) :
    ∑ k ∈ range N, phase N k^n * (f k:ℂ) = ((∑ k ∈ range N, wave N k n * f k : ℝ):ℂ) := by
  let g := fun k => phase N k^n * (f k:ℂ)
  have h : g N = g 0 := by
    have e := r 0 (Nat.zero_le _)
    rw [Nat.sub_zero] at e
    simp only [g,e,phase,(Momentum.primitive p _).mpr (dvd_refl _),
      Nat.cast_zero,(Momentum.primitive p _).mpr (dvd_zero _)]
  have a : ∑ k ∈ range N, g k = ∑ k ∈ range N, conj (g k) := by
    rw [← reflected p g h]
    refine sum_congr rfl fun k v => ?_
    have q := (mem_range.mp v).le
    simp only [g,r k q,phase_reverse p q,map_mul,map_pow,Complex.conj_ofReal]
  change ∑ k ∈ range N, g k = _
  rw [Complex.ofReal_sum]
  apply mul_left_cancel₀ (show (2:ℂ) ≠ 0 by norm_num)
  rw [two_mul]
  exact (congrArg ((∑ k ∈ range N, g k) + ·) a).trans (by
    rw [← sum_add_distrib,mul_sum]
    exact sum_congr rfl fun k _ => by
      rw [Complex.add_conj]
      simp [g,wave_pow,Complex.mul_re])

#print axioms reflected
#print axioms odd_zero
#print axioms omega_reverse
#print axioms transform

end YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier

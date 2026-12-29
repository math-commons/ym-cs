import CloverShellRotorTests
/-! Weighted cylinder norms with a variable floor. This allows an interaction touching a chosen position to be applied repeatedly. -/
set_option autoImplicit false
open Filter Finset MeasureTheory
open scoped Topology Classical
noncomputable section
namespace YMCS.Marked.Patch
variable {ι E : Type*} [LinearOrder ι] [MeasurableSpace E]
    {S T A B : Finset ι} {i : ι} {f g W H : (ι → E) → ℂ}
    {r s p q K L M : ℝ} {μ : Measure (ι → E)}

variable {w : ι → ℝ} {d b : ℝ}

def Tracks (μ : Measure (ι → E)) (A : Finset ι) (w : ι → ℝ) (d : ℝ)
    (W : (ι → E) → ℂ) (M : ℝ) :=
  ∀ {S : Finset ι} {p : ℝ} {f : (ι → E) → ℂ}, Local S p f →
    ∀ b : ℝ, 0 ≤ b → d ≤ b → (∀ i ∈ S, w i ≤ b) →
      ‖∫ x, W x * f x ∂μ‖ ≤ M * 2^(S ∩ A).card * p * b

structure Weighted (μ : Measure (ι → E)) (A : Finset ι) (w : ι → ℝ) (d : ℝ)
    (H : (ι → E) → ℂ) (K : ℝ) : Prop where
  price : Price μ A H K
  shift : ∀ {W : (ι → E) → ℂ} {M : ℝ}, Integrable W μ → 0 ≤ M → Tracks μ A w d W M →
    Tracks μ A w d (W*H) (M*K)

lemma Weighted.mono (u : Weighted μ A w d H K) (h : K ≤ L) : Weighted μ A w d H L := by
  refine ⟨u.price.mono h,?_⟩
  intro W M a m r S p f t b z y v
  exact (u.shift a m r t b z y v).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h m)
      (by positivity)) t.nn) z)

lemma Weighted.mul (u : Weighted μ A w d f p) (v : Weighted μ A w d g q) :
    Weighted μ A w d (f*g) (p*q) := by
  refine ⟨u.price.mul v.price,?_⟩
  intro W M a m r
  rw [← mul_assoc,← mul_assoc]
  exact v.shift (integrable_right a u.price.meas u.price.bound) (mul_nonneg m u.price.nn)
    (u.shift a m r)

lemma Weighted.power (u : Weighted μ A w d f p) (n : ℕ) :
    Weighted μ A w d (f^n) (p^n) := by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero]
    refine ⟨by simpa using Local.one.price μ A,?_⟩
    intro W M a m r
    rwa [mul_one,mul_one]
  | succ n ih =>
    rw [pow_succ,pow_succ]
    exact ih.mul u

end YMCS.Marked.Patch
end

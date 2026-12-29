import PeakVariations
/-!
# A logarithmic cutoff and the quantitative stability contradiction
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Peak

variable {m : ℕ} {c C D X Y Z T E δ : ℝ}

/-- X and Y are the squared exterior and adjoint norms of the test.
Z is the squared full covariant derivative. E pays the derivative of
the scalar cutoff. δ bounds the individual stability and field errors. -/
theorem derivative (s : -δ ≤ X + T) (i : X + Y = Z + T)
    (x : X ≤ 2*E + δ) (y : Y ≤ 2*E + δ) (q : D ≤ 2*Z + 2*E) :
    D ≤ 14*E + 8*δ := by linarith only [s,i,x,y,q]

def cut (m : ℕ) (f : ℕ → ℝ) := ∑ j ∈ range m, f j

theorem dyadic (f : ℕ → ℝ) (h : ∀ j, j < m → f j ≤ C/(m:ℝ)^2) :
    cut m f ≤ C / m := by
  refine (sum_le_sum (s:=range m) (fun j w => h j (mem_range.mp w))).trans_eq ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  by_cases p : m = 0
  · simp [p]
  have v : (m:ℝ) ≠ 0 := by exact_mod_cast p
  field_simp

theorem impossible (f : ℕ → ℝ) (h : ∀ j, j < m → f j ≤ C/(m:ℝ)^2)
    (p : 0 < c) (a : 56*C ≤ c*m) (b : 32*δ ≤ c) (v : 0 < m)
    (lower : c ≤ D) (s : -δ ≤ X + T) (i : X + Y = Z + T)
    (x : X ≤ 2*cut m f + δ) (y : Y ≤ 2*cut m f + δ) (q : D ≤ 2*Z + 2*cut m f) :
    False := by
  have u : 0 < (m:ℝ) := by exact_mod_cast v
  have z : C/(m:ℝ) ≤ c/56 := (div_le_iff₀ u).mpr (by linarith only [a])
  linarith only [derivative s i x y q,dyadic f h,z,lower,b,p]

theorem select (p : 0 < c) (C : ℝ) :
    ∃ m : ℕ, 0 < m ∧ 56*C ≤ c*m := by
  obtain ⟨m,g⟩ := exists_nat_gt (max 0 (56*C/c))
  obtain ⟨w,e⟩ := max_lt_iff.mp g
  exact ⟨m,by exact_mod_cast w,((div_lt_iff₀' p).mp e).le⟩

#print axioms derivative
#print axioms dyadic
#print axioms impossible
#print axioms select

end YMCS.Peak

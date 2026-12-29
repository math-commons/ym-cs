import CloverShellBands
/-! A discrete Cauchy inequality controls total variation by the sum of local costs and a telescoping response energy. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

variable {f h : Field N → ℂ} {L : Period} {t u v : ℝ}
open scoped Classical
variable {S T : Set (Site N)} {D : Field N → ℂ}
variable {B : Fin n → Set (Site N)} {F : Fin n → Field N → ℂ}
variable {δ ρ σ : ℝ} {x y z : Site N} {X : Samples n}
variable {J A : Set (Site N)} {C E : ℝ}
variable {ε : ℝ} {c : Fin n → Site N}
variable {r u₀ : ℕ → ℝ} {m : ℕ}

lemma sum_estimate {P Q D : ℕ → ℝ} (a : ∀ j < m, 0 ≤ P j) (b : ∀ j < m, 0 ≤ Q j)
    (d : ∀ j < m, 0 ≤ D j) (q : ∀ j < m, (D j)^2 ≤ P j * Q j) :
    (∑ j ∈ range m, D j)^2 ≤ (∑ j ∈ range m, P j) * (∑ j ∈ range m, Q j) := by
  have h := sum_mul_sq_le_sq_mul_sq (range m) (fun j => Real.sqrt (P j))
    (fun j => Real.sqrt (Q j))
  have eq (f : ℕ → ℝ) (w : ∀ j < m, 0 ≤ f j) :
      (∑ j ∈ range m, Real.sqrt (f j) ^ 2) = ∑ j ∈ range m, f j :=
    sum_congr rfl (fun j e => Real.sq_sqrt (w j (mem_range.mp e)))
  rw [eq P a,eq Q b] at h
  refine le_trans (pow_le_pow_left₀ (sum_nonneg fun j e => d j (mem_range.mp e))
    (sum_le_sum fun j e => ?_) 2) h
  have i := mem_range.mp e
  rw [← Real.sqrt_mul (a j i)]
  exact Real.le_sqrt_of_sq_le (q j i)

theorem toll_sum (h : Monotone r) (p : 0 ≤ β) (k : ℤ) (c : Fin n → Site N) (m : ℕ) :
    (∑ j ∈ range m, toll (r j) (r (j+1)) β k c) ≤
      massAt (cores (r 0) c) β k - massAt (cores (r m) c) β k := by
  refine le_trans ?_ (sum_range_sub' (fun j => massAt (cores (r j) c) β k) m).le
  exact sum_le_sum fun j _ => toll_le (h (Nat.le_succ j)) p k c

end YMCS.Marked.Shell
end

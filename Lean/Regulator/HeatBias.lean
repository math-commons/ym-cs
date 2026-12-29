import HeatWeights
set_option autoImplicit false
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace YMCS.Conditioning
variable {I J : Type} [Fintype I] {K C δ : ℝ}

/-- A fixed-volume bound D is enough. The final coefficient is
independent of it and of the inverse update probability K. -/
theorem telescope {d a : ℕ → ℝ} {D : ℝ} (k : 0 < K) (p : 0 ≤ C)
    (g : ∀ n, 0 ≤ a n) (b : ∀ n, d n ≤ D*a n)
    (e : ∀ n, K*(d n-d (n+1)) ≤ C*a n)
    (q : ∀ n, K*a (n+1) ≤ (K-1/2)*a n) :
    d 0 ≤ 2*C*a 0 := by
  have s (n : ℕ) : d 0-2*C*a 0 ≤ d n-2*C*a n := by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      apply ih.trans
      apply le_of_mul_le_mul_left _ k
      linarith only [e n,mul_le_mul_of_nonneg_left (q n) p]
  by_contra! h
  let y := d 0-2*C*a 0
  have j : 0 < y := sub_pos.mpr h
  have t (n) : y ≤ D*a n := (s n).trans
    ((sub_le_self _ (mul_nonneg (by positivity) (g n))).trans (b n))
  have p₀ : 0 ≤ D := le_of_not_gt fun u => (j.trans_le (t 0)).not_ge
    (mul_nonpos_of_nonpos_of_nonneg u.le (g 0))
  have w (n : ℕ) : (n:ℝ)*y + 2*D*K*a n ≤ 2*D*K*a 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ]
      linarith only [t n,ih,mul_le_mul_of_nonneg_left (q n) p₀]
  obtain ⟨n,r⟩ := exists_nat_gt (2*D*K*a 0/y)
  exact ((div_lt_iff₀ j).mp r).not_ge ((le_add_of_nonneg_right
    (mul_nonneg (by positivity) (g n))).trans (w n))

/-- Data needed at the sequence of tests h, K h, K² h, ... .
The near-site inequality includes updating the other copies. -/
structure Updates (P : Cell I J δ) (C K : ℝ) (d : ℕ → ℝ) (a : ℕ → I → ℝ) where
  D : ℝ
  T : I → I → ℝ
  error : ℕ → I → ℝ
  positive : ∀ n i, 0 ≤ a n i
  bounded : ∀ n, d n ≤ D*cost P (a n)
  price : ∀ i, ∑ j, P.weight j*T i j ≤ P.weight i/2
  change : ∀ n j, K*a (n+1) j ≤ (K-1)*a n j + ∑ i, T i j*a n i
  defect : ∀ n, K*(d n-d (n+1)) ≤ ∑ i, error n i
  near : ∀ n i, P.near i → error n i ≤ C*(δ*a n i+other P (a n) i)
  far : ∀ n i, ¬P.near i → error n i ≤ C*a n i

theorem bias {P : Cell I J δ} {d : ℕ → ℝ} {a : ℕ → I → ℝ}
    (k : 0 < K) (p : 0 ≤ C) (h : Updates P C K d a) :
    d 0 ≤ 4*C*δ*cost P (a 0) := by
  have j := P.small
  refine (telescope k (by positivity : 0 ≤ 2*C*δ)
    (fun n => cost_nn P (h.positive n)) h.bounded (fun n => (h.defect n).trans
      (local_charge P (h.positive n) p (h.near n) (h.far n)))
    (fun n => contract P (h.positive n) h.price (h.change n))).trans_eq ?_
  ring

end YMCS.Conditioning
end

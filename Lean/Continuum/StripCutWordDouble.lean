import StripCutWordMirror
/-! A maximal real trace with a given first letter is also attained by its constant repetition. Double the initial run until it spans the first half. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

open LimitRank
namespace Strip
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

namespace Cutoff
variable {W : ℕ → ℕ → ℝ} {φ ψ : ℕ → ℕ} {a : ℝ} {u v : ℕ → ℝ} {μ h : ℝ} {Y : ℕ → ℝ}
namespace Words
open Mixed
open Matrix
open scoped ComplexOrder ComplexConjugate MatrixOrder Classical
open YMCS.StripPrice.Cut (Mat)
variable {I : Type} [Fintype I] [DecidableEq I]
    {A B T P Q : Mat I} {S : Finset (Mat I)} {d m l N : ℕ}

lemma large_run (p : ∀ X ∈ S, X.PosSemidef) (h : Ceiling S N C) (b : d ≤ 1)
    (u : N = l+d+l) (v : P ∈ S) (k : l+d ≤ r) (a : r+n = N)
    (w : B ∈ products S n) (e : (P^r*B).trace.re = C) : (P^N).trace.re = C := by
  have y : P^(r-(l+d))*B ∈ products S l := by
    have q := join_product (power_product v (r-(l+d))) w
    rwa [show r-(l+d)+n = l by omega] at q
  have q : (P^l*P^d*(P^(r-(l+d))*B)).trace.re = C := by
    rw [← Matrix.mul_assoc,← pow_add,← pow_add,Nat.add_sub_of_le k]
    exact e
  have g := mirror_top p h b u (power_product v l) (power_product v d) y q
  rwa [conjTranspose_pow,(p P v).1.eq,← pow_add,← pow_add,← u] at g

lemma constant_top (p : ∀ X ∈ S, X.PosSemidef) (h : Ceiling S N C)
    (b : d ≤ 1) (u : N = l+d+l) (v : P ∈ S) (z : 0 < r) (a : r+n = N)
    (w : B ∈ products S n) (e : (P^r*B).trace.re = C) : (P^N).trace.re = C := by
  induction n using Nat.strong_induction_on generalizing r B with
  | h n ih =>
    by_cases k : l+d ≤ r
    · exact large_run p h b u v k a w e
    have q : r ≤ l := by omega
    rw [show n = (l-r+d)+l by omega] at w
    obtain ⟨A,g,D,f,rfl⟩ := split_product.mp w
    obtain ⟨X,j,Y,y,rfl⟩ := split_product.mp g
    have t : P^r*X ∈ products S l := by
      have i := join_product (power_product v r) j
      rwa [Nat.add_sub_of_le q] at i
    have c := mirror_top p h b u t y f (by simpa only [Matrix.mul_assoc] using e)
    have i := join_product (join_product j y) (adj_product p j)
    refine ih _ (by omega) (r := r+r) (by omega) (by omega) i ?_
    rw [conjTranspose_mul,conjTranspose_pow,(p P v).1.eq,
      ← Matrix.mul_assoc _ Xᴴ,trace_mul_comm _ (P^r)] at c
    simpa only [pow_add,Matrix.mul_assoc] using c

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end

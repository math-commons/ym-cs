import StripCutWordCap
/-! A finite collection of transfer factors. Splitting, adjoints, and exact length bookkeeping for the cyclic trace estimate. -/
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

def products (S : Finset (Mat I)) : ℕ → Finset (Mat I)
  | 0 => {1}
  | n+1 => S.biUnion (fun X => (products S n).image (fun Y => X*Y))

lemma zero_product : A ∈ products S 0 ↔ A = 1 := by simp [products]

lemma step_product : A ∈ products S (n+1) ↔
    ∃ X ∈ S, ∃ Y ∈ products S n, X*Y = A := by simp [products]

lemma unit_product : A ∈ products S 1 ↔ A ∈ S := by
  rw [step_product]
  simp [zero_product]

lemma split_product : A ∈ products S (m+n) ↔
    ∃ X ∈ products S m, ∃ Y ∈ products S n, X*Y = A := by
  induction m generalizing A with
  | zero => simp [zero_product]
  | succ m ih =>
    rw [Nat.succ_add,step_product]
    constructor
    · rintro ⟨X,h,Y,k,rfl⟩
      obtain ⟨D,e,E,f,rfl⟩ := ih.mp k
      exact ⟨X*D,step_product.mpr ⟨X,h,D,e,rfl⟩,E,f,Matrix.mul_assoc _ _ _⟩
    rintro ⟨X,h,Y,k,rfl⟩
    obtain ⟨D,e,E,f,rfl⟩ := step_product.mp h
    exact ⟨D,e,E*Y,ih.mpr ⟨E,f,Y,k,rfl⟩,(Matrix.mul_assoc _ _ _).symm⟩

lemma join_product (h : A ∈ products S m) (q : B ∈ products S n) :
    A * B ∈ products S (m+n) := split_product.mpr ⟨A,h,B,q,rfl⟩

lemma power_product (h : A ∈ S) (n : ℕ) : A^n ∈ products S n := by
  induction n with
  | zero => exact zero_product.mpr (pow_zero _)
  | succ n ih => exact step_product.mpr ⟨A,h,A^n,ih,(pow_succ' _ _).symm⟩

lemma adj_product (p : ∀ X ∈ S, X.PosSemidef) (h : A ∈ products S n) :
    Aᴴ ∈ products S n := by
  induction n generalizing A with
  | zero =>
    obtain rfl := zero_product.mp h
    exact zero_product.mpr conjTranspose_one
  | succ n ih =>
    obtain ⟨X,a,Y,b,rfl⟩ := step_product.mp h
    rw [conjTranspose_mul,(p X a).1.eq]
    exact join_product (ih b) (unit_product.mpr a)

lemma middle_pos (p : ∀ X ∈ S, X.PosSemidef) (b : d ≤ 1) (h : A ∈ products S d) :
    A.PosSemidef := by
  rcases Nat.eq_zero_or_pos d with rfl|v
  · rw [zero_product.mp h]
    exact PosSemidef.one
  rw [show d = 1 by omega] at h
  exact p _ (unit_product.mp h)

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end

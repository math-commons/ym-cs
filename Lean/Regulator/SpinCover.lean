import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Diagonal comparison on a common finite spin cover

The lower spaces can use different signs. Their columns are extended
to the same larger space. This is an intertwiner, without division
by the number of sheets. All entries can be in a coefficient algebra.
-/

namespace YMCS.SpinCover
open Matrix Finset Real Filter
noncomputable section

variable {I J K R : Type*} [Fintype I] [Fintype J] [NormedRing R]
    {L : Matrix J I R} {A B : Matrix J J R} {a b : Matrix I I R}

theorem multiply (ha : A * L = L * a) (hb : B * L = L * b) :
    (A * B) * L = L * (a * b) := by
  rw [Matrix.mul_assoc, hb, ← Matrix.mul_assoc, ha, Matrix.mul_assoc]

theorem inverse [DecidableEq I] [DecidableEq J]
    (ha : A * L = L * a) (left : B * A = 1) (right : a * b = 1) :
    B * L = L * b := by
  calc
    B * L = B * (L * (a * b)) := by rw [right, Matrix.mul_one]
    _ = L * b := by
      rw [← Matrix.mul_assoc L, ← ha, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc B, left, Matrix.one_mul]

variable [DecidableEq I] [DecidableEq J]

theorem power (ha : A * L = L * a) (n : ℕ) :
    A^n * L = L * a^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact multiply ih ha

theorem partialSum (ha : A * L = L * a)
    {𝕜 : Type*} [Monoid 𝕜] [DistribMulAction 𝕜 R] [SMulCommClass 𝕜 R R]
    [IsScalarTower 𝕜 R R] (c : ℕ → 𝕜) (n : ℕ) :
    (∑ k ∈ range n, c k • A^k) * L = L * (∑ k ∈ range n, c k • a^k) := by
  rw [Matrix.sum_mul, Matrix.mul_sum]
  apply sum_congr rfl
  intro i _
  rw [Matrix.smul_mul, Matrix.mul_smul, power ha]

omit [DecidableEq I] [DecidableEq J] in
theorem pass {S : ℕ → Matrix J J R} {s : ℕ → Matrix I I R}
    (step : ∀ n, S n * L = L * s n)
    (hS : Tendsto S atTop (nhds A)) (hs : Tendsto s atTop (nhds a)) :
    A * L = L * a := by
  have l : Tendsto (fun n => S n * L) atTop (nhds (A * L)) :=
    ((continuous_id.matrix_mul (continuous_const (y := L))).tendsto A).comp hS
  have r : Tendsto (fun n => L * s n) atTop (nhds (L * a)) :=
    (((continuous_const (y := L)).matrix_mul continuous_id).tendsto a).comp hs
  simp_rw [step] at l
  exact tendsto_nhds_unique l r

def lift (π : J → I) (s : J → R) : Matrix J I R :=
  Matrix.of fun x i => if π x = i then s x else 0

omit [DecidableEq J] in
theorem diagonal (π : J → I) (s : J → R) (x : J)
    (hx : s x = 1) (h : A * lift π s = lift π s * a) :
    a (π x) (π x) =
      ∑ y : J, if π y = π x then A x y * s y else 0 := by
  have k := congrArg (fun T => T x (π x)) h
  simp only [Matrix.mul_apply,lift, Matrix.of_apply, hx, mul_ite, mul_zero,
    ite_mul, zero_mul, one_mul] at k
  simpa using k.symm

omit [DecidableEq J] in
theorem apply_lift (π : J → I) (s : J → R)
    (h : A * lift π s = lift π s * a) (v : I → R) (x : J) :
    (A *ᵥ (fun y => s y * v (π y))) x = s x * (a *ᵥ v) (π x) := by
  have hl (w : I → R) : lift π s *ᵥ w = fun y => s y * w (π y) := by
    ext y
    simp [lift,mulVec,dotProduct,ite_mul]
  rw [← hl, mulVec_mulVec, h, ← mulVec_mulVec, hl]

theorem one_sheet (π : J → I) (s : J → R) (x : J)
    (hx : s x = 1) (hs : ∀ y, ‖s y‖ ≤ 1) (h : A * lift π s = lift π s * a)
    (d : J → ℝ) {N r C : ℝ} (hl : 0 ≤ r)
    (sep : ∀ y, π y = π x → y ≠ x → N ≤ d y)
    (bound : ∑ y, exp (r*d y)*‖A x y‖ ≤ C) :
    ‖a (π x) (π x) - A x x‖ ≤ exp (-(r*N))*C := by
  let z := fun y => if π y = π x then A x y * s y else (0:R)
  have start : a (π x) (π x) = ∑ y, z y := diagonal π s x hx h
  have main : z x = A x x := by simp [z,hx]
  have eq := sum_erase_add univ z (mem_univ x)
  rw [main] at eq
  rw [start, ← eq, add_sub_cancel_right]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left bound (exp_pos _).le)
  rw [mul_sum]
  refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg
    (erase_subset x univ) (by intros; positivity))
  intro y hy
  dsimp only [z]
  split
  · rename_i same
    have le := sep _ same (mem_erase.mp hy).1
    have cmp : 1 ≤ exp (-(r*N)) * exp (r*d y) := by
      rw [← exp_add,one_le_exp_iff]
      linarith only [mul_le_mul_of_nonneg_left le hl]
    rw [← mul_assoc]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (hs y)).trans
      (le_mul_of_one_le_left (norm_nonneg _) cmp))
  · rw [norm_zero]
    positivity

variable [Fintype K] [DecidableEq K]

theorem two_sheets {a' : Matrix K K R} (π : J → I) (q : J → K)
    (s t : J → R) (x : J) (d : J → ℝ) {N r C : ℝ}
    (hs : s x = 1) (ht : t x = 1)
    (bs : ∀ y, ‖s y‖ ≤ 1) (bt : ∀ y, ‖t y‖ ≤ 1)
    (h : A * lift π s = lift π s * a) (h' : A * lift q t = lift q t * a')
    (hl : 0 ≤ r)
    (sep : ∀ y, π y = π x → y ≠ x → N ≤ d y) (proj : ∀ y, q y = q x → π y = π x)
    (bound : ∑ y, exp (r*d y)*‖A x y‖ ≤ C) :
    ‖a' (q x) (q x) - a (π x) (π x)‖ ≤ 2*(exp (-(r*N))*C) := by
  rw [two_mul]
  rw [← sub_sub_sub_cancel_right _ _ (A x x)]
  exact (norm_sub_le _ _).trans (add_le_add
    (one_sheet q t x ht bt h' d hl (fun y he => sep _ (proj y he)) bound)
    (one_sheet π s x hs bs h d hl sep bound))

end
end YMCS.SpinCover

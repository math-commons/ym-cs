import ForceReach

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series

variable {β τ : ℝ} {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    (B : Branch l M β τ A) (old : Solved τ (fine l M) β C A) (ht : 0 < τ)

variable (W : Form (bare l M τ (normalizedAction β A) 1 1))


namespace Bound
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : E →ₗ[ℝ] E}

lemma perpendicular (s : T.IsSymmetric) (x y : E)
    (h : ∀ a : ℝ, inner ℝ (T x) x ≤ inner ℝ (T (x+a • y)) (x+a • y)) :
    inner ℝ (T x) y = 0 := by
  let w := inner ℝ (T x) y
  let u := inner ℝ (T y) y
  have j : IsLocalMin (fun a : ℝ => a^2 * u + 2 * (a * w)) 0 := by
    apply Eventually.of_forall
    intro a
    have q := h a
    rw [HighForm.expand s,map_smul,real_inner_smul_left,real_inner_smul_right,
      real_inner_smul_right] at q
    dsimp [u,w]
    linarith
  have d : HasDerivAt (fun a : ℝ => a^2 * u + 2 * (a * w)) (2*w) 0 := by
    simpa using! (((hasDerivAt_id' (0:ℝ)).pow 2).mul_const u).add
      (((hasDerivAt_id' (0:ℝ)).mul_const w).const_mul 2)
  exact (mul_eq_zero.mp (j.hasDerivAt_eq_zero d)).resolve_left two_ne_zero

lemma energy_norm (s : T.IsSymmetric) {K : ℝ} (k : 0 < K)
    (h : ∀ y, 0 ≤ inner ℝ (T y) y ∧ inner ℝ (T y) y ≤ K * ‖y‖^2)
    (x : E) : ‖T x‖^2 ≤ K * inner ℝ (T x) x := by
  have e := (h ((-K) • x + T x)).1
  rw [HighForm.expand s,map_smul,real_inner_smul_left,real_inner_smul_right,
    real_inner_smul_left,real_inner_self_eq_norm_sq] at e
  apply le_of_mul_le_mul_left _ k
  linarith [(h (T x)).2]

end Bound

include old ht in
theorem force_local {x : Site M} {v : Space M} (a : focused v x)
    (j : Free l M) (far : 13 < dist (anchor l M j) (corner l M x)) :
    W.op (response B v) j = 0 := by
  let X := response B v
  let Y : Space2 l M := PiLp.single 2 j (W.op X j)
  have e : inner ℝ (W.op X) Y = 0 := by
    refine Bound.perpendicular W.symm X Y ?_
    intro t
    have k (i : Free l M) (hi : dist (anchor l M i) (corner l M x) ≤ 13) :
        X i = (X + t • Y) i := by
      have n : i ≠ j := by rintro rfl; exact far.not_ge hi
      simp [Y,n]
    have f := localized_force old a k
    have h := actual_minimum B old ht v (X + t • Y)
    have hb := (Schur.history (tower_properties (data old).2.1).1).1
    rw [normalized_vacuum old W,normalized_vacuum old W]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    change vacuumQ _ _ _ _ _ _ X ≤ _ at h
    linarith
  change W.op X j = 0
  rw [PiLp.inner_apply,sum_eq_single j] at e
  · rw [show Y j = W.op X j from PiLp.single_eq_same _ _ _,real_inner_self_eq_norm_sq] at e
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp e)
  · intro i _ n
    simp [Y,n]
  · simp


end
end YMCS.Torus.Vacuum.Slice

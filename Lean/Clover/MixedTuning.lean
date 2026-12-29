import MixedEnter
import CoarseIntegral
/-!
# Choose the physical cutoff before the size of the light rows

The admissible fluctuation parameter can shrink with K. The upper bound
on the actual physical cutoff is uniform in K. The scale, its radii and
the classical price C have already been fixed.
-/
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.TwoFields.Coarse
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {m H : ℝ} (s : Scale l m H)
open YMCS.Vertices YMCS.Mixed

theorem mixed_prepare (C : ℝ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ K : ℝ, ∃ ε : ℝ, 0 < ε ∧
      ∀ {t δ : ℝ}, 0 < t → t ≤ ε → t ≤ δ → δ ≤ δ₀ →
      ∃ P, Ready s C P ∧ P.t = t ∧ P.δ = δ ∧ P.u = δ₀ / max 1 K ∧ light P * K ≤ 1 := by
  let A := max 1 (max (supportPrice s C) (totalPrice s C))
  let r := highRadius s
  let δ₀ := r / (1048576 * A)
  have p : 0 < A := lt_max_of_lt_left zero_lt_one
  have hr : 0 < r := highRadius_pos s
  have pos : 0 < δ₀ := by unfold δ₀; positivity
  have y : A*δ₀ / r = 1/1048576 := by
    unfold δ₀
    field_simp
  refine ⟨δ₀,pos,fun K => ?_⟩
  let L := max 1 K
  have hl : 0 < L := lt_max_of_lt_left zero_lt_one
  let u := δ₀/L
  have hu : 0 < u := div_pos pos hl
  have eu : u ≤ δ₀ := div_le_self pos.le (le_max_left _ _)
  refine ⟨min (u/8) (packCut l u),lt_min (by positivity) (pack_pos l hu),?_⟩
  intro t δ ht l₀ b e
  obtain ⟨a,k⟩ := le_min_iff.mp l₀
  have d : t < u := by linarith
  have z := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left e p.le) hr.le).trans_eq y
  have z' := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left eu p.le) hr.le).trans_eq y
  let P : Parameters := ⟨t,r,u,δ,A,ht,hr,d.le,b,
    le_max_left _ _,z',z.trans (by norm_num)⟩
  refine ⟨P,⟨⟨rfl,le_max_of_le_right (le_max_left _ _),d⟩,
    le_max_of_le_right (le_max_right _ _),k,by change 6*t < u; linarith,by
      change 6*(A*δ/r) ≤ 1/4
      linarith⟩,rfl,rfl,rfl,?_⟩
  refine (mul_le_mul_of_nonneg_left (show K ≤ L from le_max_right _ _)
    (light_pos P).le).trans_eq ?_
  change 1048576 * A * (δ₀/L) / r * L = 1
  unfold δ₀
  field_simp

#print axioms mixed_prepare
end
end YMCS.Torus.Vacuum.Slice.TwoFields.Coarse

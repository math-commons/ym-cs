import BandVariational

/-!
# A one dimensional near-equality estimate for every vector
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.Band
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
variable {F : Box} {x y z t s K L R ε δ α μ : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {X : ℕ → ℝ} {f : ℝ → ℝ}
open YMCS.Marked InfiniteBox
variable {l : ℕ} {S : ℝ}
variable {d : ℕ}
variable {W : ℕ → ℝ} {B C D e b : ℝ}
variable {b₀ : ℕ → ℝ}
open Strip.Cutoff Integrated
variable {β w : ℕ → ℝ}
open scoped InnerProductSpace ComplexConjugate
variable {H : Strip.Cutoff.Panel} {m r : ℕ} {c : ℝ}
  {v : Fin d → V H}
variable {u o : V H} {A B' : V H →ₗ[ℂ] V H}

def rest (o u : V H) := u - ⟪o,u⟫_ℂ • o

lemma ortho_rest (h : ‖o‖ = 1) (u : V H) : ⟪o,rest o u⟫_ℂ = 0 := by
  simp [rest,inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K,h]

lemma norm_rest (h : ‖o‖ = 1) (u : V H) :
    ‖rest o u‖^2 + ‖⟪o,u⟫_ℂ‖^2 = ‖u‖^2 := by
  have w := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (⟪o,u⟫_ℂ • o) (rest o u) (by rw [inner_smul_left,ortho_rest h,mul_zero])
  rw [show ⟪o,u⟫_ℂ • o + rest o u = u by unfold rest; abel,norm_smul,h,mul_one] at w
  linarith

def peak (a : 0 < Fintype.card H.J) := listing H ⟨0,a⟩

lemma other {i : H.J} (a : 0 < Fintype.card H.J) (h : i ≠ peak a) :
    (basis H).e i ≤ Strip.Cutoff.raw H 1 := by
  apply beyond
  intro f
  have t := (mem_filter.mp f).2
  have eq : (listing H).symm i = ⟨0,a⟩ := Fin.ext (Nat.eq_zero_of_le_zero
    (Nat.le_of_lt_succ t))
  exact h (by rw [← (listing H).apply_symm_apply i,eq]; rfl)

lemma outside (a : 0 < Fintype.card H.J) (m : ℕ) (u : V H) :
    (Strip.Cutoff.raw H 0 ^ m - Strip.Cutoff.raw H 1 ^ m) *
      ‖rest (frame H (peak a)) u‖^2 ≤ Strip.Cutoff.raw H 0 ^ m * ‖u‖^2 - ray H m u := by
  let q := Strip.Cutoff.raw H 1 ^ m
  let E := Strip.Cutoff.raw H 0 ^ m
  let z (i : H.J) := ‖⟪u,frame H i⟫_ℂ‖^2
  have su : ∑ i, z i = ‖u‖^2 := by
    simp_rw [z,← entry_norm]
    rw [← Complex.re_sum,(frame H).sum_inner_mul_inner,inner_self_eq_norm_sq_to_K]
    simp only [RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow,Complex.ofReal_re]
  have ray_bd : ray H m u ≤ q * ‖u‖^2 + (E-q)*z (peak a) := by
    rw [ray,← (frame H).sum_inner_mul_inner,Complex.re_sum]
    calc
      _ ≤ ∑ i, (q*z i + if i = peak a then (E-q)*z i else 0) := by
        apply sum_le_sum
        intro i _
        rw [tick_coeff,entry_norm]
        split
        · rw [← add_mul,add_sub_cancel]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ ((basis H).nn i) (tick_top H i) m) (sq_nonneg _)
        · next b =>
            rw [add_zero]
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ ((basis H).nn i) (other a b) m) (sq_nonneg _)
      _ = _ := by rw [sum_add_distrib,← mul_sum,su,sum_ite_eq',if_pos (mem_univ _)]
  have nr : ‖rest (frame H (peak a)) u‖^2 + z (peak a) = ‖u‖^2 := by
    unfold z
    rw [norm_inner_symm]
    exact norm_rest ((frame H).orthonormal.norm_eq_one _) u
  change (E-q)*_ ≤ E*_ - _
  rw [eq_sub_of_add_eq nr]
  linarith

#print axioms ortho_rest
#print axioms norm_rest
#print axioms other
#print axioms outside

end YMCS.Five.Exterior.Slab.Band

import SchurSource
/-!
# Comparing any reconstructed Gaussian to the bare noise in operator norm
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Block

open scoped RealInnerProductSpace

open YMCS.Marked.FiniteLevel.MixedUV.Axial
open YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
open YMCS.Torus hiding face
open ProbabilityTheory MeasureTheory
variable {L : ℕ+} {β : ℝ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {C : Schur.Cov (cube L)} {τ : ℝ} {J : E →L[ℝ] Config L}

omit [FiniteDimensional ℝ E] in
theorem Readout.contract {D : Type*} {q : D → D → ℝ} {A : E → D} (h : Readout q A)
    (s : ∀ u v, q u v = q v u) (z : E) : q (A z) (A z) ≤ ‖z‖^2 := by
  obtain ⟨v,_,a,b⟩ := h.energy (A z) s
  have c : 0 ≤ ‖v-z‖^2 := sq_nonneg _
  rw [norm_sub_sq_real] at c
  linarith only [a,b z,c]

theorem energy_fee (A : Config L) : curvatureEnergy (M:=cube L) A = form A A :=
  sum_congr rfl fun i _ => bare_faces A i

omit [FiniteDimensional ℝ E] in
theorem noise_bound (r : Schur.Orbit τ (cube L) β C) (ht : 0 < τ)
    (h : Readout (metric β C) J) (z : E) :
    (Schur.floorMetric τ * β) * ‖(whiten L).comp J z‖^2 ≤ ‖z‖^2 := by
  rw [ContinuousLinearMap.comp_apply,whiten_exact,← energy_fee]
  exact (orbit_control r ht _).trans
    (h.contract (metric_energy (Schur.history (r.history ht)).2.1).symm z)

def sectionMap (J : E →L[ℝ] Config L) : E →L[ℝ] Config L :=
  (produce L).comp ((whiten L).comp J)

omit [FiniteDimensional ℝ E] in
theorem section_flat (J : E →L[ℝ] Config L) (z : E) : flat (sectionMap J z-J z) :=
  whiten_flat (J z)

theorem contraction_dual {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [FiniteDimensional ℝ G] {u : ℝ} (p : 0 ≤ u) (T : E →L[ℝ] G)
    (h : ∀ z, u * ‖T z‖^2 ≤ ‖z‖^2) (v : G) : u * ‖T.adjoint v‖^2 ≤ ‖v‖^2 := by
  let w := T.adjoint v
  by_cases g : ‖w‖^2 = 0
  · rw [show ‖T.adjoint v‖^2 = 0 from g,mul_zero]
    exact sq_nonneg _
  have e : ‖w‖ ^ 2 = ⟪v,T w⟫ := by
    rw [← ContinuousLinearMap.adjoint_inner_left,real_inner_self_eq_norm_sq]
  have b : ‖w‖^2 ≤ ‖v‖ * ‖T w‖ :=
    e.trans_le ((le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using norm_inner_le_norm (𝕜:=ℝ) v (T w)))
  apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (sq_nonneg _) (Ne.symm g))
  calc
    _ = u * (‖w‖^2)^2 := by change u * ‖w‖^2 * _ = _; ring
    _ ≤ u * (‖v‖ * ‖T w‖)^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sq_nonneg _) b _) p
    _ = ‖v‖^2 * (u * ‖T w‖^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h w) (sq_nonneg _)

#print axioms Readout.contract
#print axioms energy_fee
#print axioms noise_bound
#print axioms section_flat
#print axioms contraction_dual

end YMCS.Curvature.Block

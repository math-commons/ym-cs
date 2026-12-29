import SignedFiveCorePoint
/-! Simultaneous restriction of the physical torus and the reference cube, each with its own Z. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


variable {n j : ℕ} {v u B C l c t : ℝ} {q : Mesh 1}
variable {x : Fin n → Site N} {A : Fin n → Field N → ℂ}
variable {J : (Field N → ℂ) → ℂ}

def flatFirst (k : ℤ) (t : ℝ) (q : Mesh 1) :=
  ((flatTarget (beta 1 q.a) k t (diag 0) (0 : Site q.sides)).re -
    (flatTarget (beta 1 q.a) k t (diag 0) (0 : Site (cube q.ref))).re) / q.a^3

lemma first_divide (q : Mesh 1) (j : ℕ) :
    (q.a^(j+4+1)*beta 1 q.a + q.a^(j+4+1)*beta 1 q.a) / q.a^3 = 8*q.a^(j+1) := by
  have a := q.pos
  rw [beta,mul_one,show j+4+1=j+1+4 by omega,pow_add _ (j+1)]
  field_simp
  ring

theorem flat_first_rate (k : ℤ) (h : L ∈ sizes) (p : 0 < l) (y : 0 < c) (j : ℕ) :
    ∀ᶠ q : Mesh 1 in approach thermalNode L, ∀ t : ℝ, c*MarkFlow.radius (beta 1 q.a/l) ≤ t →
      |flatFirst k t q - firstReal k q| ≤ q.a^(j+1) := by
  have d := flat_target_rate k (L:=fun _ => 1) (fun _ => zero_lt_one) p y (j+1+4)
  filter_upwards [flat_target_rate k h p y (j+1+4),(ref_grid_limit L).eventually d,
    spare_power L 8 j] with q a b e t z
  rw [flatFirst,firstReal,← sub_div,abs_div,abs_of_pos (pow_pos q.pos _),sub_sub_sub_comm,
    ← Complex.sub_re,← Complex.sub_re]
  refine le_trans ?_ ((first_divide q (j+1)).le.trans e)
  exact div_le_div_of_nonneg_right ((abs_sub _ _).trans
    (add_le_add ((Complex.abs_re_le_norm _).trans (a t z _ 0))
      ((Complex.abs_re_le_norm _).trans (b t z _ 0)))) (pow_pos q.pos _).le

end YMCS.Marked.Shell.LocalPhase
end

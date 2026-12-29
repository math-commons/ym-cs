import CloverPatch
/-! Reflection positivity for polynomials in the six signed clover fields.
All expectations retain the original complex density. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology
namespace YMCS.Marked
open Torus
variable {n : ℕ} {R S g h c : ℝ} {k : ℤ}
open Torus.Rigid
variable {N : Shape} {β : ℝ}
open Half Reversal Bridge.Plane
open scoped ComplexConjugate ComplexOrder
namespace LinkRP
variable {r : ℕ}

variable (e : (N 2).val = r+1+r+1)

theorem positive (h : 0 ≤ β) (k : ℤ) {F : Field N → ℂ} (w : Continuous F)
    (q : ∀ U, F (fill (early e U)) = F U) :
    0 ≤ expectation β k (fun U => F U * conj (F (reflectField U))) := by
  obtain ⟨C,H⟩ := isCompact_univ.exists_bound_of_continuousOn w.continuousOn
  have t := link_rp e h k (w.comp fill_cont).measurable
    (fun p => show ‖F (fill p)‖ ≤ C from H _ (Set.mem_univ _))
  unfold expectation
  apply divide _ N h
  simpa only [Function.comp_apply,← patch_reflection e,q,mul_assoc] using t

lemma conj_Q (a β : ℝ) (k : ℤ) (m : ℕ+) (p : Label) (x : Site N) (U : Field N) :
    conj (Q a β k m p x U) = Q a β k m p x U := by
  have z : center β (-k) m p = center β k m p := target_neg β k p (0 : Site (cube m))
  change star _ = _
  rw [Q_star,Q,Q,z]

lemma conj_parity (p : Label) : conj (parity 2 p) = parity 2 p := by
  unfold parity
  split <;> simp

variable {ι : Type} [Fintype ι]

include e in
theorem polynomial (h : 0 ≤ β) (a : ℝ) (k : ℤ) (m : ℕ+) (d : ι → ℕ)
    (p : ∀ i, Fin (d i) → Label) (x : ∀ i, Fin (d i) → Site N)
    (c : ι → ℂ) (hx : ∀ i j, margin r 2 (x i j)) :
    0 ≤ expectation β k (fun U =>
      (∑ i, c i * ∏ j, Q a β k m (p i j) (x i j) U) *
      (∑ i, conj (c i) * ∏ j, (parity 2 (p i j) * Q a β k m (p i j) (reflectSite (x i j)) U))) := by
  let F : Field N → ℂ := fun U => ∑ i, c i * ∏ j, Q a β k m (p i j) (x i j) U
  have w : Continuous F := continuous_finsetSum _ fun i _ =>
    continuous_const.mul (continuous_finsetProd _ fun j _ =>
      ((Y_continuous β (x i j) (p i j)).sub continuous_const).div_const _)
  have q (U) : F (fill (early e U)) = F U := by
    simp only [F,local_Q e U a β k m _ (hx _ _)]
  simpa only [F,map_sum,map_mul,map_prod,conj_parity,conj_Q,reflected_Q] using positive e h k w q

include e in
theorem pair (h : 0 ≤ β) (a : ℝ) (k : ℤ) (m : ℕ+) (p : Label) {x : Site N}
    (hx : margin r 2 x) :
    0 ≤ parity 2 p * moment a β k m (fun _ : Fin 2 => p) ![x,reflectSite x] := by
  have w : Continuous (Q a β k m p x) :=
    ((Y_continuous β x p).sub continuous_const).div_const _
  have q := positive e h k w (fun U => local_Q e U a β k m p hx)
  rw [moment,← factor_out]
  simpa only [map_mul,conj_parity,conj_Q,reflected_Q,Fin.prod_univ_two,Matrix.cons_val_zero,
    Matrix.cons_val_one,mul_left_comm (Q a β k m p x _) (parity 2 p)] using q

end LinkRP

end YMCS.Marked
end

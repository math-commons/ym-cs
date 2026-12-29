import SignedFiveRemainder
/-! A signed estimate for local errors on fields that satisfy the energy restriction. -/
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


variable {u v B c l : ℝ}

lemma split_select (β : ℝ) (k : ℤ) (h : Box r F) (u : ℝ) :
    expectation β k (F - select u F) =
      expectation β k F - expectation β k (select u F) := by
  have b := h.select_big u
  simp only [expectation,Pi.sub_apply,mul_sub,integral_sub (integ β k h.meas h.small)
    (integ β k b.meas b.small),sub_div]

lemma local_split (q : Cheap N β k r) (g : ActionTail k β B N r) (h : Box r F)
    (a : 0 < u) (b : ∀ U, cost r U ≤ v → ‖F U‖ ≤ u) :
    ‖expectation β k F‖ ≤ 2*u + Real.exp (B*((r:ℝ)+1)^3 - β*v/16) := by
  have z : Rare r v (select u F) := by
    intro U e
    by_contra! j
    exact e (if_neg (not_lt.mpr (b U j.le)))
  have y := g r le_rfl _ (h.select_big u) v z
  have t : ∀ U, ‖(F - select u F) U‖ ≤ u := by
    intro U
    by_cases p : u < ‖F U‖
    · simpa [select,p] using a.le
    simpa [select,p] using le_of_not_gt p
  have c := q.small (h.select_rest u) a t
  rw [split_select _ _ h] at c
  exact (sub_le_iff_le_add.mp ((norm_sub_norm_le _ _).trans c)).trans
    (add_le_add le_rfl y)

def Strong (N : Shape) (β : ℝ) (k : ℤ) (r : ℕ) (v u : ℝ) :=
  ∀ F : Field N → ℂ, Box r F → (∀ U, cost r U ≤ v → ‖F U‖ ≤ u) →
    ‖expectation β k F‖ ≤ 3*u

theorem signed_discount (k : ℤ) (h : L ∈ sizes) (p : 0 < l) (d : 0 < c) (r j : ℕ) :
    ∀ᶠ q : Mesh 1 in approach thermalNode L,
      Strong q.sides (beta 1 q.a) k r (c*MarkFlow.radius (beta 1 q.a/l)) (q.a^(j+1)) := by
  have a := fit_fixed L r
  obtain ⟨C,b,v⟩ := local_tail k h a
  obtain ⟨D,_,y⟩ := LogVolume.fixed L r
  filter_upwards [v,all_complex k h a zero_lt_one,y,(large_beta (r:=id) (spacing L)).eventually
    (absorb_power C D p d b.le (j+1))] with o z x t m F g w
  have h₁ := m _ t _ le_rfl
  have e := o.pos
  rw [id_eq,show 4/beta 1 o.a = o.a by rw [beta,mul_one]; field_simp] at h₁
  refine (local_split (fun U a => (x U a).trans (by norm_num)) z g (pow_pos e _) w).trans ?_
  linarith only [h₁]

end YMCS.Marked.Shell.LocalPhase
end

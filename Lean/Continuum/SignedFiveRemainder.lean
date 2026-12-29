import SignedFiveLegs
/-! If the test is uniformly small on all low-energy fields, only its large part pays the tail bound. -/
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


variable {u v B : ℝ}

def Cheap (N : Shape) (β : ℝ) (k : ℤ) (r : ℕ) :=
  ∀ F : Field N → ℂ, Box r F → ‖expectation β k F‖ ≤ 2

lemma Box.multiply (a : Box r F) (b : Box r G) : Box r (fun U => F U * G U) := by
  refine ⟨a.meas.mul b.meas,fun U => ?_,fun U V h => ?_⟩
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (a.small _)).trans (b.small _)
  rw [a.localize _ _ h,b.localize _ _ h]

lemma Box.shrink (h : Box r F) (p : 0 < u) (l : ∀ U, ‖F U‖ ≤ u) :
    Box r (fun U => F U / (u:ℂ)) := by
  refine ⟨h.meas.div_const _,fun U => ?_,fun U V e => ?_⟩
  · rw [norm_div,Complex.norm_real,Real.norm_of_nonneg p.le,div_le_one p]
    exact l U
  rw [h.localize _ _ e]

lemma Cheap.small (q : Cheap N β k r) (a : Box r F) (p : 0 < u)
    (l : ∀ U, ‖F U‖ ≤ u) : ‖expectation β k F‖ ≤ 2*u := by
  have b := q _ (a.shrink p l)
  rw [expect_div,norm_div,Complex.norm_real,Real.norm_of_nonneg p.le,div_le_iff₀ p] at b
  exact b

def select (u : ℝ) (F : Field N → ℂ) (U : Field N) :=
  if u < ‖F U‖ then F U else 0

lemma Box.select_big (h : Box r F) (u : ℝ) : Box r (select u F) := by
  refine ⟨Measurable.ite (measurableSet_lt measurable_const h.meas.norm)
    h.meas measurable_const,fun U => ?_,fun U V e => ?_⟩
  · unfold select
    split
    · exact h.small U
    simp
  simp only [select,h.localize _ _ e]

lemma Box.select_rest (h : Box r F) (u : ℝ) : Box r (F - select u F) := by
  refine ⟨h.meas.sub (h.select_big u).meas,fun U => ?_,fun U V e => ?_⟩
  · by_cases b : u < ‖F U‖ <;> simp [select,b,h.small _]
  simp only [Pi.sub_apply,select,h.localize _ _ e]

end YMCS.Marked.Shell.LocalPhase
end

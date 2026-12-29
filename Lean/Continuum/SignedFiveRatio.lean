import SignedFiveCommon
/-! Normalize by the signed fraction retained simultaneously at all marks. -/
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

variable {n i : ℕ} {v u B C δ : ℝ} {f : Probe}
variable {x : Fin n → Site N} {s : Fin n → Probe} {t : Fin n → ℝ}
variable {A : Fin n → Field N → ℂ}

def fraction (β : ℝ) (k : ℤ) (x : Fin n → Site N) (v : ℝ) :=
  expectation β k ((allowed x v).indicator (fun _ => 1))

def law (β : ℝ) (k : ℤ) (x : Fin n → Site N) (v : ℝ) (F : Field N → ℂ) :=
  expectation β k ((allowed x v).indicator F) / fraction β k x v

def baseBound (n : ℕ) (B : ℝ) := 4^n * Real.exp (n*B)

lemma base_ge (n : ℕ) (b : 0 ≤ B) : 1 ≤ baseBound n B :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
    (Real.one_le_exp_iff.mpr (by positivity))

lemma Products.raw (q : Products β k N n B) (x : Fin n → Site N) (h : ∀ j, Box 7 (A j)) :
    ‖expectation β k (scatter x A)‖ ≤ baseBound n B := by
  simpa [baseBound] using q x A h (fun _ => 0) (fun _ => le_rfl) (fun _ U _ => cost_pos _ U)

lemma unit_box (N : Shape) : Box 7 (fun _ : Field N => (1:ℂ)) :=
  ⟨measurable_const,fun _ => (norm_one).le,fun _ _ _ => rfl⟩

lemma Products.fraction_bound (q : Products β k N n B) (p : 0 ≤ β) (x : Fin n → Site N) (d : 0 ≤ v) :
    ‖1 - fraction β k x v‖ ≤ n * jointPrice n B β v := by
  have y : scatter x (fun _ _ => 1) = fun _ => 1 := by funext U; simp [scatter]
  have t := q.discard x (fun _ => unit_box N) d
  have a : expectation β k (fun _ : Field N => 1) = 1 := by
    simp only [expectation,mul_one]
    exact div_self (norm_pos_iff.mp (zpos p k N))
  rw [y,a] at t
  exact t

lemma Products.law_bound (q : Products β k N n B) (x : Fin n → Site N) (p : 0 ≤ β)
    (h : ∀ j, Box 7 (A j)) (d : 0 ≤ v) (b : n * jointPrice n B β v ≤ u) (l : u ≤ 1/2) :
    ‖law β k x v (scatter x A) - expectation β k (scatter x A)‖ ≤
      2*(baseBound n B*u+u) := by
  let E := expectation β k (scatter x A)
  let J := expectation β k ((allowed x v).indicator (scatter x A))
  have z := (q.fraction_bound p x d).trans b
  have t := one_quotient E (E-J) (1-fraction β k x v) (z.trans l)
  rw [sub_sub_cancel,sub_sub_cancel] at t
  exact t.trans (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul (q.raw x h) z (norm_nonneg _) (le_trans (norm_nonneg _) (q.raw x h)))
    ((q.discard x h d).trans b)) (by norm_num))

end YMCS.Marked.Shell.LocalPhase
end

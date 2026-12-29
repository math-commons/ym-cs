import SignedFivePatchDense
/-! When witnesses are too sparse the extra coefficients alone control the interval. -/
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


open Torus.Bridge
variable {ι : Type} {S A B : Finset ι} {w s d y a b n j : ℕ}
variable {x : ι → Index} {u : ι → Probe} {q : Mesh 1}

variable {f : Probe} {t c l : ℝ} {i : ℕ}

variable {R E : Finset ι}

lemma thin_count [DecidableEq ι] (h : (j+3)*(A ∩ S).card ≤ A.card) :
    (j+2)*(w*A.card) ≤ (j+1+2)*w*(A \ S).card := by
  have v := card_sdiff_add_card_inter A S
  have u : (j+2)*A.card ≤ (j+1+2)*(A \ S).card := by
    rw [← v] at h ⊢
    linarith
  rw [mul_left_comm,mul_comm (j+1+2),mul_assoc]
  exact Nat.mul_le_mul_left _ u

lemma thin_line [DecidableEq ι] (a : q.a ≤ 1) (w : ℕ) (S A : Finset ι) (u : ι → Probe)
    (x : ι → Index) (d : (j+3)*(A ∩ S).card ≤ A.card) (U : Input) :
    (line A x (temporary a (j+1) w S u)).f U ≤ (q.a^(j+2))^(w*A.card) := by
  let g := fun i => if i ∉ S then (q.a^(j+1+2))^w else 1
  refine le_trans (b:=∏ i ∈ A, g i) ?_ ?_
  · simp only [line]
    refine prod_le_prod (fun i _ => (carried (x i) (temporary a (j+1) w S u i)).pos U) ?_
    intro i _
    by_cases b : i ∈ S
    · simp only [g,b,not_true_eq_false,if_false]
      exact (carried _ _).hi _
    simp only [g,b,not_false_eq_true,if_true,temporary,if_false,carried,lowerProbe]
    exact mul_le_of_le_one_right (pow_nonneg (pow_nonneg q.pos.le _) _) ((u i).hi _)
  have b : A.filter (fun x => x ∉ S) = A \ S := by ext i; simp
  unfold g
  rw [← prod_filter,b,prod_const,← pow_mul,← pow_mul,← pow_mul]
  rw [← Nat.mul_assoc (j+1+2)]
  exact pow_le_pow_of_le_one q.pos.le a (thin_count d)

end YMCS.Marked.Shell.LocalPhase
end

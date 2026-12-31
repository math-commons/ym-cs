import JetLocalWord
/-!
# Dimension independent error on a sparse perturbation of the high field
-/
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Jet.Sparse
open Vertices CountableRows Torus Torus.Vacuum
variable {ι α : Type} (V : Input ι α Colour.Triple ℂ) (P : Parameters)
    (v : α → ℂ) (X : ι → Colour.Triple)

variable [LinearOrder ι] {S : Finset ι} (h : pulse S X)
    (hv : ∀ a, ‖v a‖ ≤ 1) (row : Row V P)

def remainder (P : Parameters) (S : Finset ι) (D : ℕ) :=
  S.card * P.C * (P.t/P.r)^D

include h hv row in
lemma sparse_sum (D : ℕ) (F : Finset α) (lo : ∀ a ∈ F, D ≤ V.p a) :
    (∑ a ∈ F, ‖letter V P v X a‖) ≤ remainder P S D := by
  let y := fun a => Real.exp (8*(V.S a).card) * V.charge P a
  have n (a) : 0 ≤ y a := mul_nonneg (Real.exp_pos _).le (V.charge_nn P a)
  have hp := P.tp
  have rp := P.rp
  calc
    _ ≤ ∑ a ∈ F, (∑ i ∈ S, if i ∈ V.S a then y a else 0) * (P.t/P.r)^D := by
      refine sum_le_sum fun a ha => ?_
      have z : ∀ i ∈ S, 0 ≤ if i ∈ V.S a then y a else 0 := by
        intro i _
        split
        · exact n a
        exact le_rfl
      by_cases e : letter V P v X a = 0
      · rw [e,norm_zero]
        exact mul_nonneg (sum_nonneg z) (by positivity)
      obtain ⟨i,hi,b⟩ := occupied V P v X h a e
      refine (price V P v X h a (lo a ha) (hv a)).trans
        (mul_le_mul_of_nonneg_right ?_ (by positivity))
      refine le_trans ?_ (single_le_sum z hi)
      rw [if_pos b]
      exact le_mul_of_one_le_left (V.charge_nn P a) (Real.one_le_exp (by positivity))
    _ ≤ _ := by
      rw [← sum_mul,sum_comm,remainder]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [← nsmul_eq_mul,← sum_const]
      refine sum_le_sum fun i _ => ?_
      rw [← sum_filter]
      exact row F i

include h hv row in
theorem absolute (D : ℕ) :
    Summable (fun a => if D ≤ V.p a then letter V P v X a else 0) ∧
    ‖∑' a, if D ≤ V.p a then letter V P v X a else 0‖ ≤ remainder P S D := by
  let f := fun a => if D ≤ V.p a then letter V P v X a else 0
  have b (F : Finset α) : (∑ a ∈ F, ‖f a‖) ≤ remainder P S D := by
    simpa only [f,apply_ite norm,norm_zero,sum_filter] using
      sparse_sum V P v X h hv row D (F.filter (fun a => D ≤ V.p a))
        (fun _ u => (mem_filter.mp u).2)
  have t := summable_of_sum_le (fun a => norm_nonneg (f a)) b
  exact ⟨t.of_norm,(norm_tsum_le_tsum_norm t).trans (Real.tsum_le_of_sum_le (fun a => norm_nonneg (f a)) b)⟩

#print axioms absolute
end YMCS.Curvature.Jet.Sparse
end

import SourceNorm
/-!
# Costs compose under multiplication and linear combinations
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus

open Finset

namespace SiteCut

open MeasureTheory
open scoped ComplexConjugate ComplexOrder
variable {N : Shape}

namespace Cost
variable {P Q : Field N → ℂ} {x y : ℝ}

lemma mono (h : Cost P x) (d : x ≤ y) : Cost P y := by
  intro W b q
  obtain ⟨a,e,t⟩ := h W b q
  have p := mul_le_mul_of_nonneg_left d q.2.1
  exact ⟨a,e.trans p,fun F => (t F).trans p⟩

lemma mul (h : Cost P x) (d : Cost Q y) : Cost (fun U => P U * Q U) (x*y) := by
  intro W b q
  simpa only [mul_assoc] using d _ _ (h W b q)

lemma add (h : Cost P x) (d : Cost Q y) : Cost (fun U => P U + Q U) (x+y) := by
  intro W b q
  simp only [mul_add]
  have p := h W b q
  have z := d W b q
  refine ⟨p.1.add z.1, add_nonneg p.2.1 z.2.1,fun F => ?_⟩
  simp only [add_mul]
  rw [integral_add (p.int F) (z.int F)]
  exact (norm_add_le _ _).trans (add_le_add (p.2.2 F) (z.2.2 F))

lemma sub (h : Cost P x) (d : Cost Q y) : Cost (fun U => P U - Q U) (x+y) := by
  intro W b q
  simp only [mul_sub,mul_add]
  have p := h W b q
  have z := d W b q
  refine ⟨p.1.sub z.1,add_nonneg p.2.1 z.2.1,fun F => ?_⟩
  simp only [sub_mul]
  rw [integral_sub (p.int F) (z.int F)]
  exact (norm_sub_le _ _).trans (add_le_add (p.2.2 F) (z.2.2 F))

lemma scalar (N : Shape) (z : ℂ) : Cost (N:=N) (fun _ => z) ‖z‖ := by
  intro W b q
  refine ⟨q.1.mul continuous_const,mul_nonneg q.2.1 (norm_nonneg _),fun F => ?_⟩
  simp_rw [mul_right_comm _ z (F.eval _)]
  rw [integral_mul_const,norm_mul]
  exact mul_le_mul_of_nonneg_right (q.2.2 F) (norm_nonneg _)

lemma joint (F : Sources N) : Cost F.eval 1 := by
  intro W b q
  rw [mul_one]
  refine ⟨q.1.mul F.continuous,q.2.1,fun G => ?_⟩
  let H : Sources N := ⟨fun e g => F.fn e g * G.fn e g,fun e => (F.cont e).mul (G.cont e),
    fun e g => by rw [norm_mul]; exact mul_le_one₀ (F.bound e g) (norm_nonneg _) (G.bound e g)⟩
  simpa only [H,Sources.eval,prod_mul_distrib,mul_assoc] using q.2.2 H

lemma atom (e : Place N) {f : SU → ℂ} (p : Continuous f) (q : ∀ g, ‖f g‖ ≤ 1) :
    Cost (fun U => f (U e)) 1 := by
  let F : Sources N := ⟨fun i => if e = i then f else fun _ => 1,
    fun _ => by split <;> first | exact p | exact continuous_const,
    fun i g => by split; exact q _; simp⟩
  have t : F.eval = fun U => f (U e) := by
    funext U
    simp [F,Sources.eval,ite_apply]
  rw [← t]
  intro W b q
  exact joint F W b q

end Cost

end SiteCut

#print axioms SiteCut.Cost.mono
#print axioms SiteCut.Cost.mul
#print axioms SiteCut.Cost.add
#print axioms SiteCut.Cost.sub
#print axioms SiteCut.Cost.scalar
#print axioms SiteCut.Cost.joint
#print axioms SiteCut.Cost.atom

end FiveBox
end YMCS.Marked.FiniteLevel

import CloverResponseCharge
import CloverResponseLocality
/-! Replace slots in increasing order, leaving a detached spectator at each step. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Replicas
open Torus Torus.Rigid Cyclic
open Stencil
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

variable {f h : Field N → ℂ} {L : Period} {t u v : ℝ}
open scoped Classical
variable {S T : Set (Site N)} {D : Field N → ℂ}
variable {B : Fin n → Set (Site N)} {F : Fin n → Field N → ℂ}

structure Islands (B : Fin n → Set (Site N)) (F : Fin n → Field N → ℂ) : Prop where
  cont : ∀ i, Continuous (F i)
  pairwise : ∀ i j, i ≠ j → Isolated (B i) (B j)
  away : ∀ i j, i ≠ j → Detached (B i) (F j)

def stage (B : Fin n → Set (Site N)) (F : Fin n → Field N → ℂ)
    (β : ℝ) (m : ℕ) (j : Fin n) :=
  if j.val < m then relax (B j) β (F j) else F j

def others (B : Fin n → Set (Site N)) (F : Fin n → Field N → ℂ)
    (β : ℝ) (i : Fin n) (U : Field N) :=
  ∏ j ∈ univ.erase i, stage B F β i.val j U

lemma others_cont (h : Islands B F) (β : ℝ) (i : Fin n) : Continuous (others B F β i) := by
  refine continuous_finsetProd _ fun j _ => ?_
  unfold stage
  split
  · exact relax_cont _ _ (h.cont _)
  exact h.cont _

lemma others_away (h : Islands B F) (β : ℝ) (i : Fin n) : Detached (B i) (others B F β i) := by
  intro U V
  refine prod_congr rfl fun j y => ?_
  have e := (mem_erase.mp y).1
  unfold stage
  split
  · exact relax_away (h.pairwise j i e) β (h.away i j e.symm) U V
  exact h.away i j e.symm U V

lemma before (B : Fin n → Set (Site N)) (F : Fin n → Field N → ℂ)
    (β : ℝ) (i : Fin n) (U : Field N) :
    (∏ j, stage B F β i.val j U) = F i U * others B F β i U := by
  rw [← mul_prod_erase _ _ (mem_univ i)]
  simp only [stage,lt_self_iff_false,if_false,others]

lemma after_one (B : Fin n → Set (Site N)) (F : Fin n → Field N → ℂ)
    (β : ℝ) (i : Fin n) (U : Field N) :
    (∏ j, stage B F β (i.val+1) j U) = relax (B i) β (F i) U * others B F β i U := by
  rw [← mul_prod_erase _ _ (mem_univ i)]
  have t : stage B F β (i.val+1) i = relax (B i) β (F i) := if_pos (by omega)
  rw [t]
  refine congrArg (_ * ·) (prod_congr rfl fun j y => ?_)
  have e := (mem_erase.mp y).1
  simp only [stage,show j.val < i.val + 1 ↔ j.val < i.val by omega]

end YMCS.Marked.Replicas
end

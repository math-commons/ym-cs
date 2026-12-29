import CloverFirst

/-! Reversing all three axes sends the Wilson operator to its adjoint
after a permutation. This works without imposing any positivity on the integrand. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology
namespace YMCS.Marked
open Torus
variable {n : ℕ} {R S g h c : ℝ} {k : ℤ}
open Torus.Rigid
variable {N : Shape} {β : ℝ}
open Matrix WilsonFree Half
open scoped ComplexConjugate
namespace Reversal

def rev (x : Site N) : Site N := fun i => -x i - 1

lemma twice (x : Site N) : rev (rev x) = x := by funext i; simp [rev]

def sitesRev : Site N ≃ Site N := ⟨rev,rev,twice,twice⟩
def stateRev : State N ≃ State N := Equiv.prodCongr sitesRev (Equiv.refl _)

def start (x : Site N) (i : Axis) := rev x - Pi.single i 1
lemma advance_rev (x : Site N) (i : Axis) : rev (step x i) = start x i := by
  funext j
  simp only [rev,step,start,Pi.sub_apply,Pi.add_apply]
  abel

lemma advance_start (x : Site N) (i : Axis) : step (start x i) i = rev x := by rw [step,start,sub_add_cancel]

lemma seam_rev (x : Site N) (i : Axis) : seam (start x i) i = seam x i := by
  simp only [seam,seam_end,start,Pi.sub_apply,Pi.single_eq_same,sub_add_cancel,
    rev,sub_eq_zero,neg_eq_iff_eq_neg,add_eq_zero_iff_eq_neg]

def rearrange (U : Field N) : Field N := fun a => U (start a.1 a.2,a.2)
def pull (U : Field N) : Field N := (rearrange U)⁻¹

lemma law : MeasurePreserving pull (prior N) (prior N) := by
  have p : MeasurePreserving rearrange (prior N) (prior N) := by
    unfold prior
    refine Bridge.preserve (by unfold rearrange; fun_prop) rfl (fun _ _ => rfl) ?_
    intro U
    refine ⟨rearrange U,?_⟩
    have e (x : Site N) (i : Axis) : start (start x i) i = x := by
      rw [← advance_rev (start x i) i,advance_start,twice]
    funext a
    simp [rearrange,e]
  have q : MeasurePreserving (fun x : Field N => x⁻¹) (prior N) (prior N) := by
    unfold prior
    exact Bridge.Strip.inverse_law
  exact q.comp p

lemma jump_rev (U : Field N) (i : Axis) (x y : Point N) :
    jump (pull U) i x y = conj (jump U i (rev y.1,y.2) (rev x.1,x.2)) := by
  have eq : step (rev y.1) i = rev x.1 ↔ step x.1 i = y.1 := by
    have a : Function.Injective (rev (N := N)) := sitesRev.injective
    have b : Function.Injective (fun v : Site N => step v i) := fun _ _ h => add_right_cancel h
    rw [← advance_start x.1 i]
    exact b.eq_iff.trans (by rw [← advance_rev,a.eq_iff,eq_comm])
  simp only [jump,Torus.shift,eq]
  split
  next h =>
    rw [← h,advance_rev,seam_rev,map_mul,← Complex.star_def,sign_star]
    rfl
  exact (map_zero _).symm

lemma fiber_rev (U : Field N) (x y : Point N) :
    fiber false (pull U) x y = fiber true U (rev x.1,x.2) (rev y.1,y.2) := by
  have h : ((rev x.1,x.2) = (rev y.1,y.2)) ↔ x=y :=
    (Equiv.prodCongr (sitesRev (N := N)) (Equiv.refl Color)).injective.eq_iff
  simp only [fiber,h,jump_rev,starRingEnd_self_apply]
  congr 1
  apply sum_congr rfl
  intro i _
  simp [kick,Rigid.change,sub_eq_add_neg,add_comm]

theorem dirac_rev (U : Field N) :
    dirac (pull U) = ((dirac U)ᴴ).submatrix stateRev stateRev := by
  ext ⟨x,c,s⟩ ⟨y,d,t⟩
  exact (fiber_entry (pull U) (x,c) (y,d) s t).symm.trans
    ((congrArg (fun A : Two => A s t) (fiber_rev U (x,c) (y,d))).trans
      (partner_entry true U (rev x,c) (rev y,d) s t))

end Reversal

end YMCS.Marked
end

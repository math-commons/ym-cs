import SignedFiveMatrix
import CloverShellOpTrace
/-! A finite integration over level sets. Only the nested upper level sets need estimates. -/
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


open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {I : Type} [Fintype I] [DecidableEq I]
variable {T A B : Mat I} {D : Cut.Frame T} {h : ℝ}

def upperMask (x : I → ℝ) (t : ℝ) (i : I) : ℝ := if t < x i then 1 else 0

def aboveFloor (x : I → ℝ) (t : ℝ) (i : I) := max (x i-t) 0

omit [DecidableEq I] in
lemma levels_step (x : I → ℝ) (a : ℝ) (u : (univ.filter (fun i => a < x i)).Nonempty) :
    ∃ b : ℝ, a < b ∧
      (univ.filter (fun i => b < x i)).card < (univ.filter (fun i => a < x i)).card ∧
        aboveFloor x a = (b-a) • upperMask x a + aboveFloor x b := by
  obtain ⟨i,w,z⟩ := exists_min_image _ x u
  have p := (mem_filter.mp w).2
  refine ⟨x i,p,card_lt_card ?_,?_⟩
  · refine ⟨fun j e => mem_filter.mpr ⟨mem_univ _,p.trans (mem_filter.mp e).2⟩,fun v => ?_⟩
    exact lt_irrefl _ (mem_filter.mp (v w)).2
  funext j
  simp only [aboveFloor,upperMask,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  split
  next t =>
    have s := z j (mem_filter.mpr ⟨mem_univ _,t⟩)
    rw [max_eq_left (sub_nonneg.mpr t.le),max_eq_left (sub_nonneg.mpr s),mul_one]
    ring
  next t =>
    rw [max_eq_right (sub_nonpos.mpr (not_lt.mp t)),mul_zero,zero_add,
      max_eq_right (sub_nonpos.mpr ((not_lt.mp t).trans p.le))]

end YMCS.Marked.Shell.LocalPhase
end

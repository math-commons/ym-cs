import TorusMarkCutoff
import TorusMarkMesh
/-! Exactly which thresholds shrink, including an unconditional statement at level zero. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Stencil
open Torus Torus.Rigid Cyclic
open YMCS.Five.Exterior.Strip.Cutoff.Words.Band.Event.Density.Wilson (halfTrace half_bounds trace_pair continuous_half)
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open Torus.Vacuum.Forest
variable {s c α P : ℝ} {m : ℕ}
variable {I : Type*} {F : Filter I} {r : I → Mesh 1} {L : Period}
open Real
variable {A B : ℝ}

def threshold (k : ℤ) (α A : ℝ) (n : ℕ) (r : Mesh 1) :=
  cutoff α A n (ratio r.sides (beta 1 r.a) k) (beta 1 r.a)

def phaseCost (k : ℤ) (r : Mesh 1) :=
  log (ratio r.sides (beta 1 r.a) k) / beta 1 r.a

theorem scale_error (a : Tendsto (fun i => (r i).a) F (𝓝 0))
    (k : ℤ) (α A : ℝ) (n : ℕ) :
    Tendsto (fun i => threshold k α A n (r i) - phaseCost k (r i) / α) F (𝓝 0) := by
  have t := large_beta a
  have d : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have h := ((tendsto_const_nhds (x:=A) |>.div_atTop t).add
    ((d.comp t).const_mul ((4*n+16:ℕ):ℝ))).div_const α
  rw [mul_zero,add_zero,zero_div] at h
  refine h.congr fun i => ?_
  simp only [Function.comp_apply,threshold,cutoff,phaseCost,div_eq_mul_inv,mul_inv_rev]
  ring

theorem scale_zero (a : Tendsto (fun i => (r i).a) F (𝓝 0)) (α A : ℝ) (n : ℕ) :
    Tendsto (fun i => threshold 0 α A n (r i)) F (𝓝 0) := by
  refine (scale_error a 0 α A n).congr fun i => ?_
  have p : 0 ≤ beta 1 (r i).a := by have := (r i).pos; unfold beta; positivity
  rw [phaseCost,ratio_zero _ p,log_one,zero_div,zero_div,sub_zero]

end YMCS.Marked.Stencil
end

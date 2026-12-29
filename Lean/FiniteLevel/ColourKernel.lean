import ColourShifts
/-!
# The rotated Wilson kernel under a local defect envelope
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus

open Finset

namespace LocalDet
open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexConjugate
open WilsonFree
variable {N : Shape}

open Vacuum (defect)
open Ward.Path RootCount

def tailRate : ℝ := rate / 2

lemma tail_pos : 0 < tailRate := half_pos rate_pos

def cost (j b : State N) := exp (tailRate * dist (site b) (site j))

lemma cost_ge (j b : State N) : 1 ≤ cost j b :=
  Real.one_le_exp_iff.mpr (mul_nonneg tail_pos.le dist_nonneg)

structure Envelope (U : Field N) (j : State N) (D : ℝ) : Prop where
  pos : 0 ≤ D
  bound : ∀ (b : State N) (x : Site N), dist (locate x) (site b) ≤ 1 →
    ∀ a : Axis, defect (U (x,a)) ≤ cost j b * D

def delta (U : Field N) (p : Fin 4) := dirac (rotated U p) - dirac (1:Field N)

lemma entry_control {U : Field N} {j : State N} {D : ℝ} (h : Envelope U j D) (i b : State N) :
    Control 24 (cost j b * D) (fun p => delta U p i b) := by
  have w := mul_nonneg (zero_le_one.trans (cost_ge j b)) h.pos
  have t (a : Axis) := hopping U i b a w (fun e => h.bound b i.1
    (by unfold site; rw [← e]; exact step_len _ _) a) (h.bound b b.1 (by simp [site]) a)
  have v := (Control.sum (k:=fun _ : Axis => 8)
    (v:=fun a p => hop (rotated U p) a i b - hop (1:Field N) a i b) t).neg
  norm_num [sum_sub_distrib,Axis] at v
  simp only [delta,Matrix.sub_apply,dirac,of_apply,sub_sub_sub_cancel_left]
  simpa only [neg_sub] using v

lemma Control.rebase {K D t : ℝ} {f : Fin 4 → ℂ} (h : Control K (t*D) f)
    (k : 0 ≤ K) (a : 1 ≤ t) : Control (K*t) D f := by
  constructor
  · intro p
    rw [mul_assoc]
    refine (h.each p).trans (mul_le_mul_of_nonneg_left ?_ k)
    rw [Real.sqrt_mul (zero_le_one.trans a)]
    exact mul_le_mul_of_nonneg_right
      ((Real.sqrt_le_iff).mpr ⟨zero_le_one.trans a,by nlinarith⟩) (Real.sqrt_nonneg _)
  · rw [mul_assoc]
    exact h.all

end LocalDet

#print axioms LocalDet.tail_pos
#print axioms LocalDet.cost_ge
#print axioms LocalDet.entry_control
#print axioms LocalDet.Control.rebase

end FiveBox
end YMCS.Marked.FiniteLevel

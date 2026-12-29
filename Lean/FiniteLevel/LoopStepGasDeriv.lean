import LoopStepGasMix
/-!
# Derivative of the normalized gas as an ordered sum of insertion differences
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Step
open Reference Vacuum.Forest

namespace Gas
variable {E V κ : Type} [Fintype κ]

def Diff (f : ℝ → Reading E V) (g : Reading E V) (t : ℝ) :=
  ∀ B v, HasDerivAt (fun s => f s B v) (g B v) t

namespace Diff
variable {f : ℝ → Reading E V} {g : Reading E V} {t : ℝ}

theorem act (d : Diff f g t) (A : Piece E V κ) :
    Diff (fun s => A.act (f s)) (A.act g) t := by
  intro B v
  by_cases h : Disjoint B A.slots
  · simp only [Piece.act,h,if_true]
    exact HasDerivAt.fun_sum (fun b _ => (d (B ∪ A.slots) (A.put b v)).const_mul (A.coef b))
  simp only [Piece.act,h,if_false]
  exact hasDerivAt_const _ _

theorem step (d : Diff f g t) (A : Piece E V κ) {z : ℝ → ℂ} {w : ℂ}
    (u : HasDerivAt z w t) :
    Diff (fun s => A.step (z s) (f s))
      (A.step (z t) g + w • A.bracket (A.step (z t) (f t))) t := by
  intro B v
  have k := (u.mul_const A.scalar).neg.cexp.fun_mul
    ((d B v).fun_add (u.fun_mul (d.act A B v)))
  rw [Piece.bracket,Piece.act_step]
  simp only [Piece.step,Piece.act_nil,
    Pi.smul_apply,Pi.add_apply,Pi.sub_apply,Pi.zero_apply,smul_eq_mul]
  convert! k using 1
  simp only [Pi.neg_apply]
  ring

omit [Fintype κ] in
theorem constant (f : Reading E V) (t : ℝ) : Diff (fun _ => f) 0 t := by
  intro B v
  exact hasDerivAt_const _ _

end Diff

variable {ι : Type} (P : ι → Piece E V κ)

def pack (z : ι → ℂ) : List ι → Reading E V → Reading E V
  | [],f => f
  | i::s,f => (P i).step (z i) (pack z s f)

def change (w : ι → ℂ) : List ι → Reading E V → Reading E V
  | [],_ => 0
  | i::s,f => w i • (P i).bracket f + change w s f

theorem step_change (A : Piece E V κ) (z : ℂ) (w : ι → ℂ) (s : List ι) (f : Reading E V) :
    A.step z (change P w s f) = change P w s (A.step z f) := by
  induction s with
  | nil =>
    have u : A.act 0 = 0 := by funext B v; simp [Piece.act]
    simp [change,Piece.step,u]
  | cons i s ih =>
    rw [change,change,Piece.step_add,Piece.step_smul,Piece.step_bracket,ih]

theorem pack_derivative (s : List ι) (f : Reading E V) {t : ℝ}
    {z : ℝ → ι → ℂ} {w : ι → ℂ}
    (u : ∀ i, HasDerivAt (fun a => z a i) (w i) t) :
    Diff (fun a => pack P (z a) s f)
      (change P w s (pack P (z t) s f)) t := by
  induction s with
  | nil => exact Diff.constant _ _
  | cons i s ih =>
    have h := ih.step (P i) (u i)
    rw [step_change,add_comm] at h
    exact h

end Gas

end Step

#print axioms Step.Gas.Diff.act
#print axioms Step.Gas.Diff.step
#print axioms Step.Gas.step_change
#print axioms Step.Gas.pack_derivative

end YMCS.Torus.WilsonLoop.Time

import CurlGreen
/-!
# Forward and backward differences on the lattice cover
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Curvature

variable {A : Type*} [AddCommGroup A] (u : Fin 3 → A)
variable (f g : A → ℂ) (F : Fin 3 → A → ℂ)

def diff (v : A) (f : A → ℂ) (x : A) : ℂ := f (x + v) - f x

lemma diff_comm (a b : A) (f : A → ℂ) : diff a (diff b f) = diff b (diff a f) := by
  funext x
  simp only [diff,add_right_comm x a b]
  ring

lemma diff_add (a : A) : diff a (f + g) = diff a f + diff a g := by
  funext x
  simp only [diff, Pi.add_apply]
  ring

lemma diff_sub (a : A) : diff a (f - g) = diff a f - diff a g := by
  funext x
  simp only [diff, Pi.sub_apply]
  ring

@[simp] lemma diff_zero (a : A) : diff a (0 : A → ℂ) = 0 := by
  funext x
  simp [diff]

def divg (F : Fin 3 → A → ℂ) :=
  diff (u 0) (F 0) + diff (u 1) (F 1) + diff (u 2) (F 2)

def back (f : A → ℂ) (i : Fin 3) := diff (-u i) f

def lap (f : A → ℂ) := divg u (back u f)

lemma lap_eq (x : A) : lap u f x =
    ∑ i : Fin 3, (2*f x - f (x + u i) - f (x - u i)) := by
  simp only [lap, divg, back, Pi.add_apply, diff, add_neg_cancel_right, Fin.sum_univ_succ,
    sub_eq_add_neg]
  simp
  ring

lemma lap_comm (v : A) : lap u (diff v f) = diff v (lap u f) := by
  simp only [lap, divg, back, diff_add, diff_comm v]

def rot (F : Fin 3 → A → ℂ) : Fin 3 → A → ℂ :=
  ![diff (u 1) (F 2) - diff (u 2) (F 1),
    diff (u 2) (F 0) - diff (u 0) (F 2),
    diff (u 0) (F 1) - diff (u 1) (F 0)]

def adj (F : Fin 3 → A → ℂ) : Fin 3 → A → ℂ :=
  ![diff (-u 2) (F 1) - diff (-u 1) (F 2),
    diff (-u 0) (F 2) - diff (-u 2) (F 0),
    diff (-u 1) (F 0) - diff (-u 0) (F 1)]

lemma adj_sub (G : Fin 3 → A → ℂ) :
    adj u (F - G) = adj u F - adj u G := by
  funext i
  fin_cases i <;> simp [adj, diff_sub] <;> abel

lemma divg_sub (G : Fin 3 → A → ℂ) :
    divg u (F - G) = divg u F - divg u G := by
  simp only [divg, Pi.sub_apply, diff_sub]
  abel

#print axioms diff_comm
#print axioms diff_add
#print axioms diff_sub
#print axioms diff_zero
#print axioms lap_eq
#print axioms lap_comm
#print axioms adj_sub
#print axioms divg_sub

end YMCS.Curvature

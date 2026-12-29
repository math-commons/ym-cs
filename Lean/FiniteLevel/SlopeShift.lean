import SlopeDeriv
/-!
# The three momentum derivatives give precisely the regulator vertices
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Terminal.Band

open Matrix YMCS.Torus
variable {a b c : ℝ} {x y z : Triple}


def step (q : Triple) (k : Fin 3) (t : ℝ) : Triple := fun i =>
  q i + if i = k then t else 0

@[simp] theorem step_zero (q : Triple) (k : Fin 3) : step q k 0 = q := by
  funext i
  simp [step]

lemma coordinate (q : Triple) (i k : Fin 3) :
    HasDerivAt (fun t => step q k t i) (if i = k then 1 else 0) 0 := by
  by_cases u : i = k
  · simp only [step,u,ite_true]
    exact (hasDerivAt_id' _).const_add _
  simp only [step,if_neg u,add_zero]
  exact hasDerivAt_const _ _

lemma sin_d (q : Triple) (i k : Fin 3) :
    HasDerivAt (fun t => sine (step q k t) i) (axisPart (cosine q) k i) 0 := by
  unfold sine
  have a := (coordinate q i k).sin
  rw [step_zero] at a
  by_cases h : i = k <;> simpa [axisPart,Pi.single_apply,h,cosine] using a

lemma even_d (q : Triple) (k : Fin 3) :
    HasDerivAt (fun t => even (step q k t)) (sine q k) 0 := by
  have f (i) := (coordinate q i k).cos
  have t := (((hasDerivAt_const (0:ℝ) (2:ℝ)).fun_sub (f 0)).fun_sub (f 1)).fun_sub (f 2)
  fin_cases k <;> simpa [even,sine] using t

theorem symbol_d (q : Triple) (k : Fin 3) :
    At (fun t => symbol (step q k t)) (vertex q k) := by
  have e := (even_d q k).ofReal_comp
  have b (i) := (sin_d q i k).ofReal_comp
  intro i j
  fin_cases i <;> fin_cases j
  · exact e.fun_add ((b 2).const_mul Complex.I)
  · exact (b 0).fun_sub ((b 1).const_mul Complex.I)
  · exact (b 0).neg.fun_sub ((b 1).const_mul Complex.I)
  exact e.fun_sub ((b 2).const_mul Complex.I)

#print axioms step_zero
#print axioms coordinate
#print axioms sin_d
#print axioms even_d
#print axioms symbol_d

end YMCS.Terminal.Band

import CloverShellHankel
/-! Temporal translation makes the mixed reflection entry a function of the sum of its arguments. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical ComplexOrder
open Half Reversal LinkRP
variable {r : ℕ} {e : (N 2).val = r+1+r+1} {u v w : ℤ}
variable {F G H : Field N → ℂ}
variable {p : Fin n → Label} {x : Fin n → Site N}
variable {m : ℕ} {q : Fin m → Label} {y : Fin m → Site N}
variable {A B C : ℝ}

lemma later_shift (x : Fin n → Site N) (u v : ℤ) :
    (fun i => later x u i + clockStep N v) = later x (u+v) := by
  funext i
  simp only [later,clock_add,add_assoc]

lemma earlier_shift (x : Fin n → Site N) (u v : ℤ) :
    (fun i => reflectSite (later x u i) + clockStep N v) =
      reflectSite ∘ later x (u-v) := by
  funext i
  simp only [later,Function.comp_apply,reflect_clock]
  simp only [sub_eq_add_neg,clock_add,clock_neg]
  abel

lemma cross_move (a β : ℝ) (k : ℤ) (p : Fin n → Label) (x : Fin n → Site N)
    (q : Fin m → Label) (y : Fin m → Site N) (u v w : ℤ) :
    crossed a β k p (later x u) q (later y v) =
      crossed a β k p (later x (u+w)) q (later y (v-w)) := by
  have g : Continuous (fun U => word a β k p (later x u) U *
      (signs q * word a β k q (reflectSite ∘ later y v) U)) :=
    (word_cont _ _ _ _ _).mul (continuous_const.mul (word_cont _ _ _ _ _))
  unfold crossed
  rw [same_expectation (slide_law (clockStep N w)) (fun U => density_slide _ U β k) _ g]
  simp only [word_slide,Function.comp_apply,later_shift,earlier_shift]

lemma middle (a β : ℝ) (k : ℤ) (p : Fin n → Label) (x : Fin n → Site N)
    (h : u+v=2*w) :
    (crossed a β k p (later x u) p (later x v)).re = height a β k p x w := by
  rw [cross_move _ _ _ _ _ _ _ _ _ (w-u),show u+(w-u)=w by omega,show v-(w-u)=w by omega]
  rfl

end YMCS.Marked.Shell
end

import CloverShellLadder
/-! Sequences of translated clover words in the positive time window. -/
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

def clockStep (N : Shape) (u : ℤ) : Site N := Pi.single 2 (u : ZMod (N 2).val)
def later (x : Fin n → Site N) (u : ℤ) := fun i => x i + clockStep N u

lemma clock_add (N : Shape) (u v : ℤ) :
    clockStep N (u+v) = clockStep N u + clockStep N v := by
  simp [clockStep,Pi.single_add]

lemma clock_zero (N : Shape) : clockStep N 0 = 0 := by simp [clockStep]

lemma clock_neg (N : Shape) (u : ℤ) : clockStep N (-u) = -clockStep N u := by
  apply eq_neg_of_add_eq_zero_left
  rw [← clock_add,neg_add_cancel,clock_zero]

lemma reflect_clock (x : Site N) (u : ℤ) :
    reflectSite (x + clockStep N u) = reflectSite x - clockStep N u := by
  funext j
  by_cases h : j = 2
  · subst j
    simp [reflectSite,mirror,rev]
    abel
  simp [clockStep,reflectSite,mirror,rev,h]

lemma word_slide (v : Site N) (a β : ℝ) (k : ℤ) (p : Fin n → Label) (x : Fin n → Site N)
    (U : Field N) :
    word a β k p x (slide v U) = word a β k p (fun i => x i+v) U := by
  simp only [word,local_slide]

def crossed (a β : ℝ) (k : ℤ) (p : Fin n → Label) (x : Fin n → Site N)
    (q : Fin m → Label) (y : Fin m → Site N) :=
  expectation β k (fun U => word a β k p x U *
    (signs q * word a β k q (reflectSite ∘ y) U))

def height (a β : ℝ) (k : ℤ) (p : Fin n → Label) (x : Fin n → Site N) (u : ℤ) :=
  (crossed a β k p (later x u) p (later x u)).re

end YMCS.Marked.Shell
end

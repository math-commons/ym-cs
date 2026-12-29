import FrozenBand

/-!
# Local probes with an exact signed clover reading on all large integer cubes
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Filter
open scoped Topology ComplexConjugate Classical ComplexOrder NNReal InnerProductSpace
namespace YMCS.Marked.InfiniteBox.Frozen
open Torus Torus.Bridge Torus.Rigid
open Discrete
open Corner.Clover (Growing Tracks recordAt)
open Choice (Converges mixture Probability Tests sumAt character)
open Selected (Model)
open Multiples (Sectors)
variable {α β : Type} {φ : Filter α} {η : α → Filter β} {G : α → Mesh 1}
variable {r s n m l : ℕ} {a : Plan m} {D : Period} {u : Period}
variable {O : α → Observation 1 m} {Y : α → Locations m} {D₀ : α → Period}
variable {p : Fin m → Label} {ξ : Locations m}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {F : CommonTime.Flow E} {ψ : StateWord → E} {R₀ : E →L[ℂ] E →L[ℂ] E}
variable {h : Model l r n F ψ R₀} {S : Sectors F ψ R₀ n} {q : Fin n → ℝ}
variable {A : α → StateWord → ℂ} {C : β → StateWord → ℂ} {f : α → ℂ} {g : β → ℂ}
variable {V : Ultrafilter α} {W : Ultrafilter β}
variable {χ : StateWord → ℂ} {x : StateWord} {R : Fin m → StateWord}


open Corner
open Corner.Clover (pairPlan reverseTick endView mirrorField signAt)
open Corner.Freeze (With Supported push face back law remoteValue)
open Five.Exterior.Counts (Thermodynamic)
open Five.Exterior.Slab.AlongTime.Pressure (retile)
open Torus.Bridge.Chart (dim Input input)
open Multiples (cardPair)
open Choice (reflection)
variable {w : Mesh 1} {μ : ℝ} {k j t : ℕ} {c b : ℂ} {N : Shape}
variable {Z : Fin m → Axis → ℤ} {Z₀ : α → Fin m → Axis → ℤ}
variable {a' : Plan n} {Z' : Fin n → Axis → ℤ}
variable {f₀ g₀ : Input → ℂ}

open Half XJ XJ.Match XJ.Match.Cross.Gram.Board
variable {x₀ y₀ : StateWord}

def nodes (N : Shape) (Z : Fin m → Axis → ℤ) (j : Fin m) (d : Axis) : ZMod (N d).val :=
  Z j d

def liftTicks (Z : Fin m → Axis → ℤ) (s : ℕ) (j : Fin m) (d : Axis) :=
  Z j d + if d=2 then (s:ℤ) else 0

def Writes (w : Mesh 1) (l : ℕ) (f : Input → ℂ) (c : ℂ) (a : Plan m)
    (Z : Fin m → Axis → ℤ) :=
  ∀ᶠ n in atTop, ∀ U : Field (dim n n n), f (input U) = c * entry w l a (nodes _ Z) U

lemma lift_entry (w : Mesh 1) (l r : ℕ) (a : Plan m) (Z : Fin m → Axis → ℤ) (A : Field N) :
    entry w l a (nodes N Z) (slide (Corner.jump N r 2) A) =
      entry w l a (nodes N (liftTicks Z (r+1))) A := by
  have e : (fun j => nodes N Z j + Corner.jump N r 2) = nodes N (liftTicks Z (r+1)) := by
    funext j d
    by_cases b : d=2 <;> simp [nodes,Corner.jump,liftTicks,b]
  rw [← e]
  simp only [entry,Q,Y_slide]
  rfl

lemma Writes.push (h : Writes w l f₀ c a Z) (s : ℕ) :
    Writes w l (push 2 s f₀) c a (liftTicks Z s) := by
  cases s with
  | zero =>
    rw [Freeze.push_zero,show liftTicks Z 0 = Z by ext;simp [liftTicks]]
    exact h
  | succ s =>
    have u : Freeze.push 2 (s+1) f₀ = f₀ ∘ offsetView s 2 := by
      funext U
      refine congrArg f₀ (funext fun z => congrArg U (Prod.ext (funext fun i => ?_) rfl))
      simp only [Freeze.row,Corner.offsetRow]
      split <;> omega
    filter_upwards [h] with n p
    intro A
    rw [u,Function.comp_apply,← offset_slide,p,lift_entry]

lemma Writes.law (v : Writes w l f₀ c a Z) (g : Thermodynamic (beta 1 w.a) l k μ) :
    law (beta 1 w.a) l f₀ = c * Periodic.frozenValue l w a Z := by
  have t := (Periodic.frozen_value g a Z).const_mul c
  suffices Tendsto (cubeRead (beta 1 w.a) l f₀) atTop
      (𝓝 (c * Periodic.frozenValue l w a Z)) from this.limUnder_eq
  refine t.congr' ?_
  filter_upwards [v,eventually_ge_atTop 2] with n p b
  rw [recordAt,Periodic.retile_eq w b,cubeRead,atBox,signed,
    show (f₀ ∘ input (N:=dim n n n)) = fun A => c * entry w l a (nodes _ Z) A from funext p]
  simp only [Torus.moment,expectation,entry]
  rw [← mul_div_assoc]
  congr 1
  rw [← integral_const_mul]
  exact integral_congr_ae (.of_forall fun A => mul_left_comm _ _ _)

#print axioms lift_entry
#print axioms Writes.push
#print axioms Writes.law

end YMCS.Marked.InfiniteBox.Frozen

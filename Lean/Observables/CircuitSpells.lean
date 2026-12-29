import CircuitDistant

/-!
# Encoding local signed probes on every sufficiently large rectangular torus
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

variable {Z₂ : α → Fin n → Axis → ℤ} {S₀ : α → ℕ} {H : ℝ} {τ : ℝ≥0}
variable {X₀ X₁ : α → Input → ℂ} {U : α → ℕ}
open Periodic (firstVolume frozenValue)

open Corner.Clover (listBatch Batch)
variable {i₀ : Fin m} {B : Batch (Fin m)} {X : B.Sites}


open Corner.Circuit (Setting InRange boxes coupling lengthens)
variable {L J T M U₀ U₁ : α → ℕ} {d : ℕ} {σ : ℝ} {o e : Axis}

def translateTicks (o : Axis) (Z : Fin m → Axis → ℤ) (s : ℕ) (j : Fin m) (i : Axis) :=
  Z j i + if i=o then (s:ℤ) else 0

def Spells (w : Mesh 1) (l r : ℕ) (f : Input → ℂ) (c : ℂ) (a : Plan m)
    (Z : Fin m → Axis → ℤ) :=
  ∀ (N : Shape), (∀ o, r < (N o).val) → ∀ A : Field N, f (input A) = c * entry w l a (nodes N Z) A

lemma Spells.weaken (h : Spells w l r f₀ c a Z) (u : r ≤ s) :
    Spells w l s f₀ c a Z :=
  fun _ b => h _ fun i => u.trans_lt (b i)

lemma translate_entry (w : Mesh 1) (l r : ℕ) (o : Axis) (a : Plan m)
    (Z : Fin m → Axis → ℤ) (A : Field N) :
    entry w l a (nodes N Z) (slide (Corner.jump N r o) A) =
      entry w l a (nodes N (translateTicks o Z (r+1))) A := by
  have e : (fun j => nodes N Z j + Corner.jump N r o) = nodes N (translateTicks o Z (r+1)) := by
    funext j d
    by_cases b : d=o <;> simp [nodes,Corner.jump,translateTicks,b]
  rw [← e]
  simp only [entry,Q,Y_slide]
  rfl

lemma Spells.push (h : Spells w l r f₀ c a Z) (o : Axis) (s : ℕ) :
    Spells w l r (push o s f₀) c a (translateTicks o Z s) := by
  cases s with
  | zero =>
    rw [Freeze.push_zero,show translateTicks o Z 0 = Z by ext;simp [translateTicks]]
    exact h
  | succ s =>
    have u : Freeze.push o (s+1) f₀ = f₀ ∘ offsetView s o := by
      funext A
      refine congrArg f₀ (funext fun z => congrArg A (Prod.ext (funext fun i => ?_) rfl))
      simp only [Freeze.row,Corner.offsetRow]
      split <;> omega
    intro N p A
    rw [u,Function.comp_apply,← offset_slide,h N p,translate_entry]

#print axioms Spells.weaken
#print axioms translate_entry
#print axioms Spells.push

end YMCS.Marked.InfiniteBox.Frozen

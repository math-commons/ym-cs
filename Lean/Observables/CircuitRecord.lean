import CircuitReflect

/-!
# From the signed rectangular integral back to a moving measurement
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

open Periodic (regulator)
open Corner.Circuit (resize physicalAt)
variable {X₂ Y₂ T₂ : α → ℕ}

lemma Spells.result (v : Spells w l r f₀ c a Z) {i j t : ℕ}
    (x : 2 ≤ i) (y : 2 ≤ j) (u : 2 ≤ t)
    (p : r < i) (q : r < j) (g : r < t) :
    atBox (beta 1 w.a) l f₀ i j t = c * recordAt l (resize w i j t) a Z := by
  have e : ∀ o, r < (dim t i j o).val := by
    intro o
    fin_cases o
    · exact lt_of_lt_of_le p (le_max_right _ _)
    · exact lt_of_lt_of_le q (le_max_right _ _)
    exact lt_of_lt_of_le g (le_max_right _ _)
  rw [recordAt,Circuit.resize_same w x y u,atBox,signed,
    show (f₀ ∘ input (N:=dim t i j)) = fun A => c * entry w l a (nodes _ Z) A from funext (v _ e)]
  simp only [Torus.moment,expectation,entry]
  rw [← mul_div_assoc]
  congr 1
  rw [← integral_const_mul]
  exact integral_congr_ae (.of_forall fun A => mul_left_comm _ _ _)

lemma shifted_read (v : Spells w l r f₀ c a Z) (z : Spells w l r g₀ b a' Z')
    (h : Local r o g₀) {i j t : ℕ} (x : 2 ≤ i) (y : 2 ≤ j) (u : 2 ≤ t)
    (p : r < i) (q : r < j) (g : r < t) (s : ℕ) :
    atBox (beta 1 w.a) l (face o r s f₀ g₀) i j t =
      (c * conj b * signAt o a') * recordAt l (resize w i j t) (pairPlan o a a')
        (Fin.append (translateTicks o Z s) (reverseTick o ∘ Z')) := by
  rw [(v.faces z h s).result x y u p q g]
  refine congrArg (c * conj b * signAt o a' * ·) (Eq.trans ?_
    (Periodic.record_translate l (resize w i j t) (pairPlan o a a')
      (Fin.append (translateTicks o Z s) (reverseTick o ∘ Z'))
    (fun j => if j=o then ((r+1:ℕ):ℤ) else 0)))
  refine congrArg (recordAt l (resize w i j t) (pairPlan o a a')) (funext fun j => funext fun d => ?_)
  cases j using Fin.addCases with
  | left j =>
    by_cases e : d=o <;> simp [translateTicks,e]
    ring
  | right j => simp [translateTicks]

#print axioms Spells.result
#print axioms shifted_read

end YMCS.Marked.InfiniteBox.Frozen

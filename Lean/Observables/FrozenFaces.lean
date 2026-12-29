import FrozenTicks

/-!
# The precise integer offsets and signs for an opposing pair of clover words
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

lemma flip (w : Mesh 1) (l : ℕ) (a : Plan m) (Z : Fin m → Axis → ℤ) (A : Field N) :
    conj (entry w l a (nodes N Z) (mirrorField 2 A)) =
      signAt 2 a * entry w l a (nodes N (reverseTick 2 ∘ Z)) A := by
  have e (i) : Corner.Clover.mirrorSite 2 (nodes N Z i) =
      nodes N (reverseTick 2 ∘ Z) i := by
    funext d
    rw [Corner.Clover.pointwise]
    by_cases t : d=2 <;> simp [nodes,reverseTick,t]
  simp only [entry,map_prod,Corner.Clover.field_flip,e,prod_mul_distrib,signAt]

lemma Writes.flip (v : Writes w l g₀ b a Z) (z : Local r 2 g₀) :
    Writes w l (back 2 r g₀) (conj b * signAt 2 a) a
      (liftTicks (reverseTick 2 ∘ Z) (r+1)) := by
  filter_upwards [v,eventually_gt_atTop r] with n p h
  intro A
  have c : (dim n n n 2).val = n-1+1 :=
    (Chart.height _ _ (by omega : 0 < n)).trans (by omega)
  let B := slide (Corner.jump _ r 2) A
  have e : g₀ (endView r r 2 (input A)) = g₀ (input (mirrorField 2 B)) := by
    rw [← end_slide c (by omega : r ≤ n-1)]
    exact z _ _ fun _ _ i j => Corner.Clover.end_view c (by omega : r ≤ n-1) B i j
  rw [Freeze.back,e,p,map_mul,Frozen.flip]
  unfold B
  rw [lift_entry,mul_assoc]

def combine (Z : Fin m → Axis → ℤ) (Z' : Fin n → Axis → ℤ) (s : ℕ) :=
  Fin.append (liftTicks Z s) (reverseTick 2 ∘ Z')

lemma joined (w : Mesh 1) (l : ℕ) (a : Plan m) (a' : Plan n) (Z : Fin m → Axis → ℤ)
    (Z' : Fin n → Axis → ℤ) (A : Field N) :
    entry w l (pairPlan 2 a a') (nodes N (Fin.append Z Z')) A =
      entry w l a (nodes N Z) A * entry w l a' (nodes N Z') A := by
  simp only [entry,Fin.prod_univ_add,pairPlan]
  have u (i) : nodes N (Fin.append Z Z') (Fin.castAdd n i) = nodes N Z i :=
    funext fun d => by simp [nodes]
  have v (i) : nodes N (Fin.append Z Z') (Fin.natAdd m i) = nodes N Z' i :=
    funext fun d => by simp [nodes]
  simp [u,v]

lemma Writes.faces (v : Writes w l f₀ c a Z) (y : Writes w l g₀ b a' Z')
    (z : Local r 2 g₀) (s : ℕ) :
    Writes w l (face 2 r s f₀ g₀) (c * conj b * signAt 2 a') (pairPlan 2 a a')
      (liftTicks (combine Z Z' s) (r+1)) := by
  have i : liftTicks (combine Z Z' s) (r+1) = Fin.append (liftTicks Z (r+s+1))
      (liftTicks (reverseTick 2 ∘ Z') (r+1)) := by
    funext j d
    cases j using Fin.addCases with
    | left j =>
      by_cases e : d=2 <;> simp [combine,liftTicks,e]
      ring
    | right j => simp [combine,liftTicks]
  rw [i]
  filter_upwards [v.push (r+s+1),y.flip z] with n p q
  intro A
  rw [Freeze.face,Pi.mul_apply,p,q,joined]
  ring

#print axioms flip
#print axioms Writes.flip
#print axioms joined
#print axioms Writes.faces

end YMCS.Marked.InfiniteBox.Frozen

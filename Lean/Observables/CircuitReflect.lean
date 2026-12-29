import CircuitSpells

/-!
# Reflection and multiplication along any coordinate axis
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

lemma flip_axis (o : Axis) (w : Mesh 1) (l : ℕ) (a : Plan m) (Z : Fin m → Axis → ℤ) (A : Field N) :
    conj (entry w l a (nodes N Z) (mirrorField o A)) =
      signAt o a * entry w l a (nodes N (reverseTick o ∘ Z)) A := by
  have e (i) : Corner.Clover.mirrorSite o (nodes N Z i) =
      nodes N (reverseTick o ∘ Z) i := by
    funext d
    rw [Corner.Clover.pointwise]
    by_cases t : d=o <;> simp [nodes,reverseTick,t]
  simp only [entry,map_prod,Corner.Clover.field_flip,e,prod_mul_distrib,signAt]


lemma Spells.flip (v : Spells w l r g₀ b a Z) (z : Local r o g₀) :
    Spells w l r (back o r g₀) (conj b * signAt o a) a
      (translateTicks o (reverseTick o ∘ Z) (r+1)) := by
  intro N h A
  let k := (N o).val - 1
  have p : r ≤ k := by have := h o; unfold k;omega
  have e : (N o).val = k+1 := by have := h o; unfold k;omega
  let B := slide (Corner.jump N r o) A
  have v₀ : g₀ (endView r r o (input A)) = g₀ (input (mirrorField o B)) := by
    rw [← end_slide e p]
    exact z _ _ fun _ _ i j => Corner.Clover.end_view e p B i j
  rw [Freeze.back,v₀,v N h,map_mul,flip_axis]
  unfold B
  rw [translate_entry,mul_assoc]

lemma join_axis (o : Axis) (w : Mesh 1) (l : ℕ) (a : Plan m) (a' : Plan n) (Z : Fin m → Axis → ℤ)
    (Z' : Fin n → Axis → ℤ) (A : Field N) :
    entry w l (pairPlan o a a') (nodes N (Fin.append Z Z')) A =
      entry w l a (nodes N Z) A * entry w l a' (nodes N Z') A := by
  simp only [entry,Fin.prod_univ_add,pairPlan]
  have u (i) : nodes N (Fin.append Z Z') (Fin.castAdd n i) = nodes N Z i :=
    funext fun d => by simp [nodes]
  have v (i) : nodes N (Fin.append Z Z') (Fin.natAdd m i) = nodes N Z' i :=
    funext fun d => by simp [nodes]
  simp [u,v]


lemma Spells.faces (v : Spells w l r f₀ c a Z) (y : Spells w l r g₀ b a' Z')
    (z : Local r o g₀) (s : ℕ) :
    Spells w l r (face o r s f₀ g₀) (c * conj b * signAt o a') (pairPlan o a a')
      (Fin.append (translateTicks o Z (r+s+1))
        (translateTicks o (reverseTick o ∘ Z') (r+1))) := by
  intro N p A
  rw [Freeze.face,Pi.mul_apply,v.push o (r+s+1) N p,y.flip z N p,join_axis]
  ring

#print axioms flip_axis
#print axioms Spells.flip
#print axioms join_axis
#print axioms Spells.faces

end YMCS.Marked.InfiniteBox.Frozen

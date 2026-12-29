import FrozenRemote

/-!
# Realize a finite set of positive octant words in one common link cube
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

def probe (w : Mesh 1) (l : ℕ) (x : StateWord) :=
  Clover.word w l (m:=x.count) ⟨x.data.labels,fun j d => (InfiniteBox.round x.data w j d).toNat⟩

lemma probe_blank (w : Mesh 1) (l : ℕ) : probe w l empty = fun _ => 1 := by
  funext U
  simp [probe,Clover.word,empty]

lemma writes_word (h : B.Room X r) (i : Fin m) (w : Mesh 1) (l : ℕ) :
    With 2 r (Clover.word w l (B.pattern X i)) ∧
    Writes w l (Clover.word w l (B.pattern X i)) 1 (B.plan i) (X i) := by
  have p := Clover.word_local w l (h.place i)
  refine ⟨⟨⟨Clover.word_cont ..,r,p⟩,p 2⟩,Eventually.of_forall fun k A => ?_⟩
  have g : embed (dim k k k) (B.pattern X i) = nodes _ (X i) := by
    funext j d
    change ((X i j d).toNat : ZMod (dim k k k d).val) = (X i j d : ZMod (dim k k k d).val)
    rw [← Int.cast_natCast,Int.toNat_of_nonneg (by have := h i j d; omega)]
  rw [Clover.word_eval w l (h.place i),g,one_mul]
  rfl

def Octant (R : Fin m → StateWord) := (listBatch R (fun _ => 1)).Positive

theorem Octant.align (a : Octant R) (v : Tendsto (fun i => (G i).a) φ (𝓝 0)) (l : ℕ) :
    ∃ H : ℝ, 0 < H ∧ (∀ j, Inside (R j).data (fun _ => H)) ∧
      ∀ j, Aligned φ G l (Discrete.initial G H) (fun i => probe (G i) l (R j)) (R j) 1 := by
  let B := listBatch R (fun _ => 1)
  have b : B.Positive := a
  obtain ⟨H,h,p⟩ := ((eventually_gt_atTop (0:ℝ)).and b.inside).exists
  refine ⟨H,h,p,fun j => ⟨fun i => B.rounded (G i) j,(B.follows v) j,?_⟩⟩
  filter_upwards [(B.follows v).room v h p] with i z
  exact writes_word z j (G i) l

#print axioms probe_blank
#print axioms writes_word
#print axioms Octant.align

end YMCS.Marked.InfiniteBox.Frozen

import FusionTransport

/-!
# Moving all saturated faces through three cyclic transfers
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.InfiniteBox.FiniteRead.Fusion
open MeasureTheory
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length priceAt)
open ThermalBound (Scalar)
open Five Five.Exterior
open scoped InnerProductSpace ComplexConjugate ComplexOrder
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K J ε : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m} {Z₀ : Period → ℝ} {α C : ℝ}

variable {F G : Field N → ℂ} {β : ℝ} {k : ℤ}
variable {ι : Type} {U : Filter ι} {A : ι → Plan m} {D : ι → ℝ}

inductive Corner : Finset Vertex → Prop where
  | base : Corner {InfiniteBox.base}
  | spin {T : Finset Vertex} : Corner T → Corner (T.image Board.turn)
  | pair {T : Finset Vertex} : Corner T → Front T → Corner (Board.join T T)

def BoardSharp (U : Filter ι) (l : ℕ) (A : ι → Plan m) (a b c : ℕ) (D : ι → ℝ)
    (g : Vertex → Prop) :=
  ∀ T : Finset Vertex, Corner T → (∀ v ∈ T, g v) → Sharp U l A a b c D T

lemma pivot (T : Finset Vertex) :
    ((T.image Board.turn).image Board.turn).image Board.turn = T := by
  have e : (Board.turn ∘ Board.turn) ∘ Board.turn = id := by
    funext v j
    fin_cases j <;> rfl
  rw [image_image,image_image,e,image_id]

variable {B E : Vertex → Prop}

lemma BoardSharp.cycle (h : BoardSharp U l A a b c D B)
    (e : ∀ v, E (Board.turn v) → B v) : BoardSharp U l (spin ∘ A) b c a D E := by
  intro T j f
  have i := h _ j.spin.spin (fun v u =>
    e v (f _ ((pivot T) ▸ mem_image_of_mem Board.turn u)))
  have r := i.cycle
  rwa [pivot] at r

theorem BoardSharp.step (h : BoardSharp U l A a b c D B) (f : Replicas.Profile l Z₀)
    (i : 0 < a) (j : 0 < b) (o : 0 < c) (v : c ≤ d) (r : ∀ᶠ z in U, Room (A z) c)
    (e : ∀ v, E (Board.turn v) → v 2 = false ∧ B v ∧ B (Board.flip 2 v)) :
    BoardSharp U l (spin ∘ A) b d a D E := by
  refine BoardSharp.cycle (B:=fun v => v 2 = false ∧ B v ∧ B (Board.flip 2 v)) ?_ e
  intro T z u
  have t : Front T := fun x g => (u x g).1
  refine (h T z (fun x g => (u x g).2.1)).transport f t i j o v r (h _ (z.pair t) ?_)
  intro x g
  rcases mem_union.mp g with k|k
  · exact (u _ k).2.1
  obtain ⟨y,p,rfl⟩ := mem_image.mp k
  exact (u _ p).2.2

theorem BoardSharp.triple (h : BoardSharp U l A n n n D (fun _ => True))
    (f : Replicas.Profile l Z₀) (o : 0 < n) (v : n ≤ d) (r : ∀ᶠ z in U, Room (A z) n) :
    Sharp U l A d d d D {base} := by
  have y := o.trans_le v
  have h₁ := h.step (E:=fun x => x 1 = false) f o o o v r (fun _ k => ⟨k,trivial,trivial⟩)
  have h₂ := h₁.step (E:=fun x => x 0 = false ∧ x 1 = false) f o y o v
    (r.mono fun _ k => k.spin_room) (fun _ k => ⟨k.2,k.1,k.1⟩)
  have h₃ := h₂.step (E:=fun x => ∀ i, x i = false) f y y o v
    (r.mono fun _ k => k.spin_room.spin_room) (fun _ k => ⟨k 1,⟨k 2,k 0⟩,k 2,k 0⟩)
  have z : spin ∘ spin ∘ spin ∘ A = A := by funext i; exact spin_three _
  rw [z] at h₃
  exact h₃ _ Corner.base (by simp [base])

#print axioms pivot
#print axioms BoardSharp.cycle
#print axioms BoardSharp.step
#print axioms BoardSharp.triple

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion

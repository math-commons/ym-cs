import CircuitTranslate

/-!
# Separated strips with different lengths on the two sides
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.Corner.Circuit
variable {m n p j N : ℕ} {x : ℝ} {f g : ℕ → ℂ}
variable {I : Type} {S : Finset I} {c : Fin m → ℂ}

variable {d k r t s a b : ℕ} {u : ℕ → ℝ} {β : ℝ}

open Torus Torus.Rigid Torus.Bridge Chart
open WilsonSlice TimeCycle Plane Strip
open Five.Exterior.Strip.Cutoff
open Five.Exterior.Strip Torus.ShortTrace
open Stress (bareList leafLog bare_valid TwoStep unitWeight)
open Freeze
open Dominance (markMass markMass_nn)
variable {l : ℕ} {Y : ℕ → Cutoff.Panel}
variable {W : ∀ j, Fin m → WilsonSlice.Mat (Y j).J}
variable {L : Fin m → Input → ℂ}
variable {ι : Type} {φ : Filter ι} {V : Ultrafilter ι}

variable {X : ι → ℕ → ℝ} {A : Fin d → ℝ} {J R : ι → ℕ}
variable {F : ι → ℕ → ℕ → ℝ} {B : ℝ}

open InfiniteBox (quad quad_limit)
variable {U : ι → ℕ → (Fin 2 → ℂ) → ℝ} {P : ι → ℝ}
variable {z : PairIndex d → ℝ}

open Five.Exterior.Slab.AlongTime
variable {a₀ b₀ r₀ n₀ s₀ t₀ : ι → ℕ} {β₀ : ι → ℝ} {L₀ : ι → Fin m → Input → ℂ}

open InfiniteBox.Crossing (realize self_real)
open scoped InnerProductSpace ComplexOrder
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable {f₀ g₀ : Input → ℂ} {F₀ G₀ : ι → Input → ℂ}

variable {Z : ι → Fin m → ℂ}

open Cyclic
variable {o : Axis} {i₀ j₀ : ℕ}

variable {D T M K : ι → ℕ}

def gap (r D : ι → ℕ) (i : ι) := D i - r i - 1
def room (T D : ι → ℕ) (i : ι) := T i - 2 * D i - 1
def turned (r : ι → ℕ) (f : ι → Input → ℂ) (i : ι) := Freeze.back 2 (r i) (f i)
def readPair (l : ℕ) (β₀ : ι → ℝ) (a b T D : ι → ℕ) (f g : ι → Input → ℂ)
    (i : ι) := atBox (β₀ i) l (push 2 (D i) (f i) * g i) (a i) (b i) (T i)

structure Separated (V : Ultrafilter ι) (l d : ℕ) (β₀ : ι → ℝ)
    (a b r T D : ι → ℕ) (f g : ι → Input → ℂ) : Prop where
  space : ∀ᶠ i in (V:Filter ι), r i < D i ∧ 2*D i < T i
  tail : Tail V l d β₀ a b (gap r D)
  right : ∀ᶠ i in (V:Filter ι), With 2 (r i) (g i)
  x : Allowed (↑V) l β₀ a b r (room T D) f
  y : Allowed (↑V) l β₀ a b r (room T D) (turned r g)

lemma fit_ticks {i : ι} (e : r₀ i < D i) (u : 2*D i < T i) :
    Freeze.ticks (r₀ i) (room T D i) (gap r₀ D i) = T i := by
  unfold Freeze.ticks room gap
  omega

lemma Separated.pair (a : Separated V l d β₀ a₀ b₀ r₀ T D F₀ G₀) :
    (fun i => pairing (β₀ i) l (a₀ i) (b₀ i) (r₀ i) (room T D i) (gap r₀ D i)
      (F₀ i) (turned r₀ G₀ i)) =ᶠ[↑V] readPair l β₀ a₀ b₀ T D F₀ G₀ := by
  filter_upwards [a.space,a.right] with i u h
  rw [pairing,fit_ticks u.1 u.2,turned,Freeze.face,back_twice h.2,
    show r₀ i + gap r₀ D i + 1 = D i by unfold gap;omega]
  rfl

lemma Separated.slide (a : Separated V l d β₀ a₀ b₀ r₀ T D F₀ G₀)
    (e : o ≠ 2) (J K : ι → ℕ) :
    Separated V l d β₀ a₀ b₀ r₀ T D (placed o J F₀) (placed o K G₀) := by
  have v : turned r₀ (placed o K G₀) = placed o K (turned r₀ G₀) :=
    funext fun _ => push_back e _ _ _
  refine ⟨a.space,a.tail,a.right.mono (fun _ y => y.push e _),a.x.push e J,?_⟩
  rw [v]
  exact a.y.push e K

#print axioms fit_ticks
#print axioms Separated.pair
#print axioms Separated.slide

end YMCS.Marked.Corner.Circuit

import CircuitSteady

/-!
# Rotation of a separated two-point reading into transverse transfer coordinates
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

def spin (F₀ : ι → Input → ℂ) (i : ι) := rename cyc (F₀ i)

lemma read_turn (u : Supported f₀) (v : Supported g₀) (β : ℝ) (l a b t s k : ℕ) :
    atBox β l (push 2 s (push 1 k f₀) * g₀) a b t =
      atBox β l (push 2 k (push 0 s (rename cyc f₀)) * rename cyc g₀) t a b := by
  rw [push_other (by decide : (1:Axis) ≠ 2)]
  rw [atBox_turn (((u.push 2 s).push 1 k).mul v).cont]
  have e (F G : Input → ℂ) : rename cyc (F * G) = rename cyc F * rename cyc G := rfl
  rw [e,push_turn,push_turn]
  rfl

lemma read_shift (u : Supported f₀) (v : Supported g₀) (β : ℝ) (l a b t s k j : ℕ) :
    atBox β l (push 2 s (push 1 (j+k) f₀) * push 1 j g₀) a b t =
      atBox β l (push 2 s (push 1 k f₀) * g₀) a b t := by
  rw [← box_shift (((u.push 1 k).push 2 s).mul v).cont β l a b t 1 j]
  rw [push_add 1 j k,push_other (by decide : (1:Axis) ≠ 2)]
  rfl

lemma readPair_shift (a : ∀ᶠ i in φ, Supported (F₀ i))
    (b : ∀ᶠ i in φ, Supported (G₀ i)) (y : j ≤ k)
    (l : ℕ) (β₀ : ι → ℝ) (a₀ b₀ T D M : ι → ℕ) :
    readPair l β₀ a₀ b₀ T D (placed 1 (stepAt M k) F₀) (placed 1 (stepAt M j) G₀)
      =ᶠ[φ] readPair l β₀ a₀ b₀ T D (placed 1 (stepAt M (k-j)) F₀) G₀ := by
  filter_upwards [a,b] with i u v
  have h := read_shift u v (β₀ i) l (a₀ i) (b₀ i) (T i) (D i) ((k-j)*M i) (j*M i)
  rw [← add_mul,Nat.add_sub_of_le y] at h
  exact h

lemma readPair_turn (a : ∀ᶠ i in φ, Supported (F₀ i))
    (b : ∀ᶠ i in φ, Supported (G₀ i)) (l : ℕ) (β₀ : ι → ℝ) (a₀ b₀ T D M : ι → ℕ) :
    readPair l β₀ a₀ b₀ T D (placed 1 M F₀) G₀
      =ᶠ[φ] readPair l β₀ T a₀ b₀ M (placed 0 D (spin F₀)) (spin G₀) :=
  (a.and b).mono fun _ i => read_turn i.1 i.2 _ _ _ _ _ _ _

#print axioms read_turn
#print axioms read_shift
#print axioms readPair_shift
#print axioms readPair_turn

end YMCS.Marked.Corner.Circuit

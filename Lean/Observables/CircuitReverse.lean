import CircuitSimultaneous

/-!
# Recover the missing shift by moving the other probe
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

lemma read_shift_zero (u : Supported f₀) (v : Supported g₀) (β : ℝ) (l a b t s k j : ℕ) :
    atBox β l (push 2 s (push 0 (j+k) f₀) * push 0 j g₀) a b t =
      atBox β l (push 2 s (push 0 k f₀) * g₀) a b t := by
  rw [← box_shift (((u.push 0 k).push 2 s).mul v).cont β l a b t 0 j]
  rw [push_add 0 j k,push_other (by decide : (0:Axis) ≠ 2)]
  rfl

lemma readPair_shift_zero (a : ∀ᶠ i in φ, Supported (F₀ i))
    (b : ∀ᶠ i in φ, Supported (G₀ i)) (y : j ≤ k)
    (l : ℕ) (β₀ : ι → ℝ) (a₀ b₀ T D M : ι → ℕ) :
    readPair l β₀ a₀ b₀ T D (placed 0 (stepAt M k) F₀) (placed 0 (stepAt M j) G₀)
      =ᶠ[φ] readPair l β₀ a₀ b₀ T D (placed 0 (stepAt M (k-j)) F₀) G₀ := by
  filter_upwards [a,b] with i u v
  have h := read_shift_zero u v (β₀ i) l (a₀ i) (b₀ i) (T i) (D i) ((k-j)*M i) (j*M i)
  rw [← add_mul,Nat.add_sub_of_le y] at h
  exact h


theorem Separated.recover (v : Separated V l d β₀ a₀ b₀ r₀ T D F₀ G₀)
    (M : ι → ℕ) {w : ℂ}
    (c : ∀ j, 0 < j → j ≤ d^2+2 →
      Tendsto (readPair l β₀ a₀ b₀ T D (placed 0 (stepAt M j) F₀) G₀) (↑V) (𝓝 w)) :
    Tendsto (readPair l β₀ a₀ b₀ T D F₀ G₀) (↑V) (𝓝 w) := by
  let k := d^2+1+2
  let F := placed 0 (stepAt M k) F₀
  have x : Separated V l d β₀ a₀ b₀ r₀ T D F G₀ := by
    have e := v.slide (by decide : (0:Axis) ≠ 2) (stepAt M k) 0
    rwa [placed_zero] at e
  have h (j) : ∃ z, Tendsto (readPair l β₀ a₀ b₀ T D F
      (placed 0 (stepAt M j) G₀)) (↑V) (𝓝 z) :=
    (v.slide (by decide : (0:Axis) ≠ 2) (stepAt M k) (stepAt M j)).limit
  choose z r using h
  have e := x.rank_right (by decide : (0:Axis) ≠ 2) M (f:=z) r
  have y (j) (t : j ≤ k) : Tendsto (readPair l β₀ a₀ b₀ T D
      (placed 0 (stepAt M (k-j)) F₀) G₀) (↑V) (𝓝 (z j)) :=
    (r j).congr' (readPair_shift_zero (v.x.legal.mono fun _ t => t.1) (v.right.mono fun _ t => t.1) t _ _ _ _ _ _ _)
  have g : z k = w := by
    refine e.extend (fun j u t => ?_) k (by unfold k;omega)
    have p : 0 < k-j := by unfold k;omega
    have q : k-j ≤ d^2+2 := by unfold k;omega
    exact tendsto_nhds_unique (y _ (by omega)) (c _ p q)
  have u := y k le_rfl
  rwa [g,Nat.sub_self,show stepAt M 0 = 0 from funext fun _ => zero_mul _,placed_zero] at u

#print axioms read_shift_zero
#print axioms readPair_shift_zero
#print axioms Separated.recover

end YMCS.Marked.Corner.Circuit

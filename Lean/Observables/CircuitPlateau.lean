import CircuitAcross

/-!
# Transverse comparison implies the aligned time plateau in a growing periodic box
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

theorem Lane.transfer (a : Lane V l d β₀ a₀ b₀ r₀ T J F₀ G₀ p)
    (v : Separated V l d β₀ a₀ b₀ r₀ T (stepAt J n) F₀ G₀)
    (M R : ι → ℕ) {w : ℂ}
    (b : ∀ j, 0 < j → j ≤ d^2+2 →
      Separated V l d β₀ T a₀ R b₀ (stepAt M j) (spin F₀) (spin G₀))
    (c : ∀ j, 0 < j → j ≤ d^2+2 →
      Tendsto (readPair l β₀ a₀ b₀ T 0 (placed 1 (stepAt M j) F₀) G₀) (↑V) (𝓝 w)) :
    Tendsto (readPair l β₀ a₀ b₀ T (stepAt J n) F₀ G₀) (↑V) (𝓝 w) := by
  let k := d^2+1+2
  let F := placed 1 (stepAt M k) F₀
  have x : Separated V l d β₀ a₀ b₀ r₀ T (stepAt J n) F G₀ := by
    have e := v.slide (by decide : (1:Axis) ≠ 2) (stepAt M k) 0
    rwa [placed_zero] at e
  have h (j) : ∃ z, Tendsto (readPair l β₀ a₀ b₀ T (stepAt J n) F
      (placed 1 (stepAt M j) G₀)) (↑V) (𝓝 z) :=
    (v.slide (by decide : (1:Axis) ≠ 2) (stepAt M k) (stepAt M j)).limit
  choose z r using h
  have e := x.rank_right (by decide : (1:Axis) ≠ 2) M (f:=z) r
  have y (j) (t : j ≤ k) : Tendsto (readPair l β₀ a₀ b₀ T (stepAt J n)
      (placed 1 (stepAt M (k-j)) F₀) G₀) (↑V) (𝓝 (z j)) :=
    (r j).congr' (readPair_shift a.support.1 a.support.2 t _ _ _ _ _ _ _)
  have g : z k = w := by
    refine e.extend (fun j u t => ?_) k (by unfold k;omega)
    have p : 0 < k-j := by unfold k;omega
    have q : k-j ≤ d^2+2 := by unfold k;omega
    exact tendsto_nhds_unique (y _ (by omega)) (a.across (b _ p q) (c _ p q) n)
  have u := y k le_rfl
  rwa [g,Nat.sub_self,show stepAt M 0 = 0 from funext fun _ => zero_mul _,placed_zero] at u

#print axioms Lane.transfer

end YMCS.Marked.Corner.Circuit

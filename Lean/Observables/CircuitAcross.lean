import CircuitRotate

/-!
# A nonzero transverse gap makes all sampled time offsets equivalent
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

variable {w : ℂ}

lemma Lane.support (a : Lane V l d β₀ a₀ b₀ r₀ T J F₀ G₀ p) :
    (∀ᶠ i in (V:Filter ι), Supported (F₀ i)) ∧ (∀ᶠ i in (V:Filter ι), Supported (G₀ i)) :=
  ⟨a.first.x.legal.mono fun _ h => h.1,a.first.right.mono fun _ h => h.1⟩

theorem Lane.across (a : Lane V l d β₀ a₀ b₀ r₀ T J F₀ G₀ p)
    (b : Separated V l d β₀ T a₀ R b₀ M (spin F₀) (spin G₀))
    (c : Tendsto (readPair l β₀ a₀ b₀ T 0 (placed 1 M F₀) G₀) (↑V) (𝓝 w)) (n : ℕ) :
    Tendsto (readPair l β₀ a₀ b₀ T (stepAt J n) (placed 1 M F₀) G₀) (↑V) (𝓝 w) := by
  have h (j) : ∃ z, Tendsto (readPair l β₀ T a₀ b₀ M
      (placed 0 (stepAt J j) (spin F₀)) (spin G₀)) (↑V) (𝓝 z) := by
    have u := b.slide (by decide : (0:Axis) ≠ 2) (stepAt J j) 0
    rw [placed_zero] at u
    exact u.limit
  choose z r using h
  have e := b.rank_left (by decide : (0:Axis) ≠ 2) J (f:=z) r
  have g (j) : Tendsto (readPair l β₀ a₀ b₀ T (stepAt J j) (placed 1 M F₀) G₀)
      (↑V) (𝓝 (z j)) :=
    (r j).congr' (readPair_turn a.support.1 a.support.2 _ _ _ _ _ _ _).symm
  have t := a.slide (by decide : (1:Axis) ≠ 2) M 0
  rw [placed_zero] at t
  have u : stepAt J 0 = 0 := funext fun _ => zero_mul _
  have y := g 0
  rw [u] at y
  rw [← tendsto_nhds_unique y c,← (t.steady g e).fixed a.period n]
  exact g n

#print axioms Lane.support
#print axioms Lane.across

end YMCS.Marked.Corner.Circuit

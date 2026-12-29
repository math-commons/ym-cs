import CircuitSlide

/-!
# The transverse shift rank at a separated positive-time reflection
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

def placed (o : Axis) (J : ι → ℕ) (F₀ : ι → Input → ℂ) (i : ι) :=
  push o (J i) (F₀ i)

def retreat (a b r n s : ι → ℕ) (o : Axis) (J : ι → ℕ) (i : ι) :=
  opposite (dim (ticks (r i) (n i) (s i)) (a i) (b i)) o (J i)

lemma Allowed.push (g : Allowed φ l β₀ a₀ b₀ r₀ n₀ F₀)
    (e : o ≠ 2) (J : ι → ℕ) : Allowed φ l β₀ a₀ b₀ r₀ n₀ (placed o J F₀) := by
  obtain ⟨B,u⟩ := g.limit
  refine ⟨g.legal.mono fun i v => v.push e _,B,?_⟩
  filter_upwards [u,g.legal] with i v w
  unfold placed charge
  rw [box_pair_shift w w e]
  exact v

lemma Allowed.translates (g : Allowed φ l β₀ a₀ b₀ r₀ n₀ F₀)
    (e : o ≠ 2) (J : ι → ℕ) (m : ℕ) :
    Limited φ l β₀ a₀ b₀ r₀ n₀ (fun i (j : Fin m) => Freeze.push o (j.val * J i) (F₀ i)) :=
  fun _ => g.push e _

theorem Tail.left (a : Tail V l d β₀ a₀ b₀ s₀)
    (p : Allowed (↑V) l β₀ a₀ b₀ r₀ n₀ F₀) (q : Allowed (↑V) l β₀ a₀ b₀ r₀ n₀ G₀)
    (e : o ≠ 2) (J : ι → ℕ)
    (u : ∀ n, Tendsto (fun i => pairing (β₀ i) l (a₀ i) (b₀ i) (r₀ i) (n₀ i) (s₀ i)
      (push o (n*J i) (F₀ i)) (G₀ i)) (↑V) (𝓝 (f n))) : Rank (d^2+1) f := by
  refine a.columns (Nat.lt_succ_self _) (p.translates e J _) ?_
  intro n
  let K := retreat a₀ b₀ r₀ n₀ s₀ o (fun i => n * J i)
  refine ⟨_,q.push e K,fun j => (u (n+j.val)).congr' ?_⟩
  filter_upwards [p.legal,q.legal] with i x y
  rw [add_mul]
  exact (advance_left x y e _ _ _ _ _ _ _ _).symm

theorem Tail.right (a : Tail V l d β₀ a₀ b₀ s₀)
    (p : Allowed (↑V) l β₀ a₀ b₀ r₀ n₀ F₀) (q : Allowed (↑V) l β₀ a₀ b₀ r₀ n₀ G₀)
    (e : o ≠ 2) (J : ι → ℕ)
    (u : ∀ n, Tendsto (fun i => pairing (β₀ i) l (a₀ i) (b₀ i) (r₀ i) (n₀ i) (s₀ i)
      (F₀ i) (push o (n*J i) (G₀ i))) (↑V) (𝓝 (f n))) : Rank (d^2+1) f := by
  refine a.rows (Nat.lt_succ_self _) (q.translates e J _) ?_
  intro n
  let K := retreat a₀ b₀ r₀ n₀ s₀ o (fun i => n * J i)
  refine ⟨_,p.push e K,fun j => (u (n+j.val)).congr' ?_⟩
  filter_upwards [p.legal,q.legal] with i x y
  rw [add_mul]
  exact (advance_right x y e _ _ _ _ _ _ _ _).symm

#print axioms Allowed.push
#print axioms Allowed.translates
#print axioms Tail.left
#print axioms Tail.right

end YMCS.Marked.Corner.Circuit

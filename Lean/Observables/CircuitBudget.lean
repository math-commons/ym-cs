import CircuitCharge

/-!
# Bounded signed diagonal readings suffice for all finite lists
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

structure Allowed (φ : Filter ι) (l : ℕ) (β₀ : ι → ℝ) (a b r n : ι → ℕ)
    (f : ι → Input → ℂ) : Prop where
  legal : ∀ᶠ i in φ, With 2 (r i) (f i)
  limit : ∃ B : ℝ, ∀ᶠ i in φ, (charge (β₀ i) l (a i) (b i) (r i) (n i) 0 (f i) (f i)).re ≤ B

def Limited (φ : Filter ι) (l : ℕ) (β₀ : ι → ℝ) (a b r n : ι → ℕ)
    (L : ι → Fin m → Input → ℂ) :=
  ∀ j, Allowed φ l β₀ a b r n (fun i => L i j)

lemma Limited.uniform (h : Limited φ l β₀ a₀ b₀ r₀ n₀ L₀) :
    ∃ B : ℝ, ∀ᶠ i in φ, Charted 2 (r₀ i) (L₀ i) ∧ ∀ j,
      (charge (β₀ i) l (a₀ i) (b₀ i) (r₀ i) (n₀ i) 0 (L₀ i j) (L₀ i j)).re ≤ B := by
  choose D e using fun j => (h j).limit
  refine ⟨∑ j, |D j|,?_⟩
  filter_upwards [eventually_all.mpr (fun j => (h j).legal),eventually_all.mpr e] with i p y
  exact ⟨⟨fun j => (p j).1,fun j => (p j).2⟩,fun j =>
    ((y j).trans (le_abs_self _)).trans
      (single_le_sum (f:=fun k => |D k|) (fun _ _ => abs_nonneg _) (mem_univ j))⟩

lemma Limited.bounded (h : Limited φ l β₀ a₀ b₀ r₀ n₀ L₀)
    (y : ∀ᶠ i in φ, 0 ≤ β₀ i) : LocalBound φ l β₀ a₀ b₀ r₀ n₀ L₀ := by
  obtain ⟨B,w⟩ := h.uniform
  intro c
  refine ⟨(∑ j, ‖c j‖ * Real.sqrt B)^2,?_⟩
  filter_upwards [w,y] with i v p
  obtain ⟨u,e⟩ := block_vectors p l (a₀ i) (b₀ i) (n₀ i) 0 v.1
  rw [← block_scaled]
  have g := gram_bound u c (B:=B) (fun j => by rw [e];exact v.2 j)
  simp only [e] at g
  exact g

lemma Allowed.cross (a : Allowed φ l β₀ a₀ b₀ r₀ n₀ F₀)
    (b : Allowed φ l β₀ a₀ b₀ r₀ n₀ G₀) :
    Limited φ l β₀ a₀ b₀ r₀ n₀ (fun i => ![G₀ i,F₀ i]) := by
  intro j
  fin_cases j
  · exact b
  exact a

#print axioms Limited.uniform
#print axioms Limited.bounded
#print axioms Allowed.cross

end YMCS.Marked.Corner.Circuit

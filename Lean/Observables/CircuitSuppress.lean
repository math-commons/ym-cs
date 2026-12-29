import CircuitBudget

/-!
# A near-null combination of signed translated strips for each macroscopic gap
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

def Dies (V : Ultrafilter ι) (l : ℕ) (β₀ : ι → ℝ) (a b r n s : ι → ℕ)
    (L : ι → Fin m → Input → ℂ) (c : ι → Fin m → ℂ) :=
  Tendsto (fun i => Freeze.scaled (β₀ i) l (a i) (b i) (r i) (n i) (L i) (s i) (c i))
    (↑V) (𝓝 0)

lemma suppression (p : 0 ≤ β) (l a b n s : ℕ) (h : Charted 2 r L) (e : d^2 < m)
    (y : ∀ j, (charge β l a b r n 0 (L j) (L j)).re ≤ B) :
    ∃ c : Fin m → ℂ, ‖c‖ = 1 ∧ Freeze.scaled β l a b r n L s c ∈ Set.Icc 0
      (unitWeight (bareList l β a b) d ^ s * ((m:ℝ) * Real.sqrt B)^2) := by
  obtain ⟨_,_,g⟩ := represent p l a b h.2 h.cont
  obtain ⟨c,w,t⟩ := g.rank n s e
  have f := bare_valid (l:ℤ) a b p
  refine ⟨c,w,g.nn ..,t.trans (mul_le_mul_of_nonneg_left ?_
    (pow_nonneg (div_nonneg (f.1 _) f.top.le) _))⟩
  obtain ⟨u,z⟩ := block_vectors p l a b n 0 h
  rw [← block_scaled]
  have q := unit_gram_bound u c (B:=B) (fun j => by rw [z];exact y j) w
  simp only [z] at q
  exact q

theorem Limited.dies (h : Limited (↑V) l β₀ a₀ b₀ r₀ n₀ L₀)
    (p : ∀ᶠ i in (V:Filter ι), 0 ≤ β₀ i) (e : d^2 < m)
    (w : Tendsto (fun i => rates l β₀ a₀ b₀ i d ^ s₀ i) (↑V) (𝓝 0)) :
    ∃ (Z : ι → Fin m → ℂ) (c : Fin m → ℂ), ‖c‖ = 1 ∧
      Tendsto Z (↑V) (𝓝 c) ∧ Dies V l β₀ a₀ b₀ r₀ n₀ s₀ L₀ Z := by
  obtain ⟨B,g⟩ := h.uniform
  have y := (p.and g).mono fun i x => suppression x.1 l (a₀ i) (b₀ i) (n₀ i)
    (s₀ i) x.2.1 e x.2.2
  obtain ⟨Z,c,u,v,t⟩ := InfiniteBox.compact_coeff y
  rw [Ultrafilter.of_coe] at v
  have f := w.mul_const (((m:ℝ) * Real.sqrt B)^2)
  rw [zero_mul] at f
  exact ⟨Z,c,u,v,tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds f
    (t.mono fun _ a => a.1) (t.mono fun _ a => a.2)⟩

#print axioms suppression
#print axioms Limited.dies

end YMCS.Marked.Corner.Circuit

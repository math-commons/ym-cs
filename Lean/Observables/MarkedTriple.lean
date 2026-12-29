import MarkedExchange

/-!
# A common positive expansion from three families of one-direction limits
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical NNReal
namespace YMCS.Five.Exterior.Counts.Crossover
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
open YMCS.Marked
open Slab.AlongTime
open Stress (bareList bare_valid)
open Corner.Clover (Window Domain aspect bulkWeight)
open Corner.Dominance (Frame)
open PrimeTrace (heat)
variable {β M σ : ℝ} {k : ℤ} {l d : ℕ}
variable {n m j i a b c s t x y u v J K : ℕ}
variable {α : Type} {φ : Filter α} {V : Ultrafilter α} {G : α → Mesh 1}
variable {L U T X Y : α → ℕ} {A B : Fin d → ℝ≥0}

open InfiniteBox.Discrete (number)
open Corner.Dominance (stretch_eq)

open Corner

variable {ρ : ℝ}

variable {T' X' Y' : α → ℕ} {f g h z : ℝ}
open PrimeTrace (elements detect read_elements heat_zero)

variable {H : α → Mesh 1} {j₀ : Axis}

variable {D : α → Mesh 1}


open Dominance (Approximates reads paid sampleSum Squared)
open Torus.Bridge Torus.Rigid
open Stress (unitWeight)
variable {r : α → ℕ} {W : α → Torus.Bridge.Chart.Input → ℂ} {C : ℝ}
variable {b₀ : Fin d → ℝ} {c₀ : α → Fin d → ℝ}

variable {S : Finset ℝ} {c b : ℝ → ℝ}

variable {I J : Type} {P : ℕ → ℝ} {D₀ : ℕ → ℝ → ℝ}
variable {κ : I → ℝ} {τ : J → ℝ} {Λ : I → ℝ → ℝ} {Γ : J → ℝ → ℝ}

variable {K₁ : Type} {υ : K₁ → ℝ}
variable {P₁ : J → K₁ → ℝ → ℝ} {P₂ : K₁ → I → ℝ → ℝ} {P₃ : I → J → ℝ → ℝ}
variable {R : I → J → K₁ → α → ℝ}

lemma Unbounded.mul (e : Unbounded κ) (q : 0 < z) : Unbounded (fun i => κ i * z) := by
  obtain ⟨u,t⟩ := e.2
  exact ⟨fun i => mul_pos (e.1 i) q,u,t.atTop_mul_const q⟩

def Lines (φ : Filter α) (S : Finset ℝ) (C : ℝ)
    (κ : I → ℝ) (τ : J → ℝ) (υ : K₁ → ℝ) (R : I → J → K₁ → α → ℝ) :=
  ∀ j k, ∃ c, BoundedOn S C c ∧ ∀ i, Tendsto (R i j k) φ (𝓝 (series S c (κ i*τ j*υ k)))

theorem all_directions [φ.NeBot] (p : ∀ x ∈ S, 0 < x)
    (e : Unbounded κ) (v : Unbounded τ) (t : Unbounded υ)
    (a : Lines φ S C κ τ υ R)
    (b : Lines φ S C τ υ κ (fun j k i => R i j k))
    (c : Lines φ S C υ κ τ (fun k i j => R i j k)) :
    ∃ q, BoundedOn S C q ∧ ∀ i j k, Tendsto (R i j k) φ (𝓝 (series S q (κ i*τ j*υ k))) := by
  choose P h x using a
  choose Q g y using b
  choose U r z using c
  have m (k : K₁) (i : I) (j : J) : Set.EqOn (P j k) (Q k i) S := by
    refine (exchange p e (v.mul (t.1 k)) (g k) (fun j => h j k) ?_ i j).symm
    intro i j
    symm
    have w := tendsto_nhds_unique (x j k i) (y k i j)
    rwa [mul_assoc, mul_comm (τ j * υ k)] at w
  have n (i : I) (j : J) (k : K₁) : Set.EqOn (Q k i) (U i j) S := by
    refine (exchange p v (t.mul (e.1 i)) (r i) (fun k => g k i) ?_ j k).symm
    intro j k
    symm
    have w := tendsto_nhds_unique (y k i j) (z i j k)
    rwa [mul_assoc, mul_comm (υ k * κ i)] at w
  obtain ⟨s,_⟩ := e.2
  obtain ⟨u,_⟩ := v.2
  refine ⟨_,r (s 0) (u 0),?_⟩
  intro i j k
  have w : series S (P j k) (κ i*τ j*υ k) = series S (U (s 0) (u 0)) (κ i*τ j*υ k) := by
    apply sum_congr rfl
    intro f q
    rw [m k (s 0) j q,n (s 0) (u 0) k q]
  rw [← w]
  exact x j k i

#print axioms Unbounded.mul
#print axioms all_directions

end YMCS.Five.Exterior.Counts.Crossover

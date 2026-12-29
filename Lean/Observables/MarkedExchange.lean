import MarkedLeading

/-!
# Consistency across two transfer directions fixes all the amplitudes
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

def Unbounded (κ : I → ℝ) := (∀ i, 0 < κ i) ∧
  ∃ r : ℕ → I, Tendsto (fun n => κ (r n)) atTop atTop

lemma match_peak (t : Tendsto P atTop atTop) (p : ∀ x ∈ S, 0 < x)
    (h : S.Nonempty) (a : ∀ n, BoundedOn S C (D₀ n)) (b : BoundedOn S C c)
    (y : ∀ n, series S (D₀ n) (P n) = series S c (P n)) :
    Tendsto (fun n => D₀ n (S.max' h)) atTop (𝓝 (c (S.max' h))) := by
  have z := ((leading t p h (fun _ => b)).sub (leading t p h a)).add_const (c (S.max' h))
  rw [sub_self,zero_add] at z
  refine z.congr fun n => ?_
  rw [y]
  ring

lemma exchange_peak (p : ∀ x ∈ S, 0 < x) (h : S.Nonempty)
    (e : Unbounded κ) (v : Unbounded τ)
    (a : ∀ i, BoundedOn S C (Λ i)) (b : ∀ j, BoundedOn S C (Γ j))
    (y : ∀ i j, series S (Λ i) (κ i*τ j) = series S (Γ j) (κ i*τ j)) (i : I) (j : J) :
    Λ i (S.max' h) = Γ j (S.max' h) := by
  obtain ⟨u,t⟩ := e.2
  obtain ⟨r,w⟩ := v.2
  have z (j) := match_peak (t.atTop_mul_const (v.1 j)) p h
    (fun n => a (u n)) (b j) (fun n => y _ j)
  exact tendsto_nhds_unique (match_peak (w.const_mul_atTop (e.1 i)) p h
    (fun n => b (r n)) (a i) (fun n => (y i _).symm))
    (tendsto_const_nhds.congr fun n => tendsto_nhds_unique (z j) (z (r n)))

theorem exchange (p : ∀ x ∈ S, 0 < x) (e : Unbounded κ) (v : Unbounded τ)
    (a : ∀ i, BoundedOn S C (Λ i)) (b : ∀ j, BoundedOn S C (Γ j))
    (y : ∀ i j, series S (Λ i) (κ i*τ j) = series S (Γ j) (κ i*τ j)) :
    ∀ i j, Set.EqOn (Λ i) (Γ j) S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : S.Nonempty
    · have m := exchange_peak p h e v a b y
      have q := S.max'_mem h
      have r := ih _ (erase_ssubset q) (fun _ g => p _ (mem_of_mem_erase g))
        (fun i _ g => a i _ (mem_of_mem_erase g))
        (fun j _ g => b j _ (mem_of_mem_erase g)) (by
          intro i j
          rw [series,series,sum_erase_eq_sub q,sum_erase_eq_sub q,m]
          exact congrArg (· - Γ j (S.max' h) * S.max' h ^ (κ i * τ j)) (y i j))
      intro i j x g
      by_cases u : x = S.max' h
      · rw [u,m i j]
      exact r i j (mem_erase.mpr ⟨u,g⟩)
    exact fun _ _ _ g => (h ⟨_,g⟩).elim

#print axioms match_peak
#print axioms exchange_peak
#print axioms exchange

end YMCS.Five.Exterior.Counts.Crossover

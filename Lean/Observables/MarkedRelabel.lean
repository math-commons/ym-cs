import MarkedGroup

/-!
# Represent a changed shape by amplitudes on the original spectral bases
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

lemma list_match (h : ∀ n, 0 < n → heat A n = heat B n) (i : Fin d) :
    ∃ j, A i = B j := by
  have e : elements ℤ A = elements ℤ B := sub_eq_zero.mp (detect (tendsto_add_atTop_nat 1)
    (by rw [map_sub,read_elements,read_elements,heat_zero,heat_zero,sub_self])
    (fun n => by rw [map_sub,read_elements,read_elements,h _ (by omega),sub_self]))
  have z := congrArg (fun x : MonoidAlgebra ℤ ℝ≥0 => x.coeff (A i)) e
  rw [PrimeTrace.multiplicity,PrimeTrace.multiplicity,Int.natCast_inj] at z
  have r : 0 < (univ.filter fun j => B j = A i).card := by
    rw [← z]
    exact Finset.card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  obtain ⟨j,b⟩ := Finset.card_pos.mp r
  exact ⟨j,(mem_filter.mp b).2.symm⟩

lemma relabel (u : 0 < f) (h : ∀ n : ℕ, 0 < n → heat B n = curve A (f*n))
    (b : ∀ j, b₀ j ∈ Set.Icc (0:ℝ) C) :
    ∃ c, BoundedOn (bases A) (d*C) c ∧ ∀ z : ℝ, 0 < z →
      series (bases A) c (f*z) = weighted B b₀ z := by
  have v (n : ℕ) (p : 0 < n) : heat B n = heat (powerList A f) n := by
    rw [h n p,← curve_heat,curve_scale]
  choose e w using list_match v
  obtain ⟨c,k,y⟩ := regroup A e b
  refine ⟨c,k,?_⟩
  intro z p
  rw [y _ (mul_pos u p),weighted]
  refine sum_congr rfl fun j _ => ?_
  rw [w]
  exact congrArg (b₀ j * ·) (Real.rpow_mul (A (e j)).prop f z)

#print axioms list_match
#print axioms relabel

end YMCS.Five.Exterior.Counts.Crossover

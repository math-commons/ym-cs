import MarkedLine

/-!
# Collect equal eigenvalue powers with the same positive base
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

def bases (A : Fin d → ℝ≥0) := (univ.image fun i => (A i:ℝ)).erase 0

def series (S : Finset ℝ) (c : ℝ → ℝ) (z : ℝ) := ∑ x ∈ S, c x*x^z

def BoundedOn (S : Finset ℝ) (C : ℝ) (c : ℝ → ℝ) :=
  ∀ x ∈ S, c x ∈ Set.Icc (0:ℝ) C

lemma bases_pos (A : Fin d → ℝ≥0) (x : ℝ) (p : x ∈ bases A) : 0 < x := by
  obtain ⟨v,u⟩ := mem_erase.mp p
  obtain ⟨i,_,rfl⟩ := mem_image.mp u
  exact (A i).prop.lt_of_ne (Ne.symm v)

lemma regroup (A : Fin d → ℝ≥0) (e : Fin d → Fin d)
    (b : ∀ j, b₀ j ∈ Set.Icc (0:ℝ) C) :
    ∃ c, BoundedOn (bases A) (d*C) c ∧ ∀ z : ℝ, 0 < z →
      series (bases A) c z = ∑ i, b₀ i * (A (e i):ℝ)^z := by
  let f := fun i => (A (e i):ℝ)
  let L := univ.image fun i => (A i:ℝ)
  let v := fun x => ∑ i ∈ univ.filter (fun j => f j = x), b₀ i
  refine ⟨v,?_,?_⟩
  · intro x _
    have t := Finset.sum_le_sum_of_subset_of_nonneg
      (filter_subset (fun j => f j = x) univ) (f:=b₀) (fun i _ _ => (b i).1)
    have h : (∑ i, b₀ i) ≤ d*C := by
      simpa using sum_le_sum (s:=univ) (fun i _ => (b i).2)
    exact ⟨sum_nonneg fun i _ => (b i).1,t.trans h⟩
  intro z p
  have y : series L v z = ∑ i, b₀ i * (A (e i):ℝ)^z := by
    have h (i : Fin d) (_ : i ∈ univ) : f i ∈ L := mem_image.mpr ⟨e i,mem_univ _,rfl⟩
    rw [series,← Finset.sum_fiberwise_of_maps_to h]
    refine sum_congr rfl fun x _ => ?_
    unfold v
    rw [Finset.sum_mul]
    refine sum_congr rfl fun i e => ?_
    exact congrArg (fun t : ℝ => b₀ i * t ^ z) (mem_filter.mp e).2.symm
  rw [← y,series,series]
  by_cases h : (0:ℝ) ∈ L
  · change (∑ x ∈ L.erase 0, v x*x^z) = _
    rw [Finset.sum_erase_eq_sub h,zero_rpow p.ne',mul_zero,sub_zero]
  rw [show bases A = L from erase_eq_of_notMem h]

#print axioms bases_pos
#print axioms regroup

end YMCS.Five.Exterior.Counts.Crossover

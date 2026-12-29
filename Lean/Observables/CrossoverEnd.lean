import CrossoverDilate

/-!
# The unit bases count the large-volume endpoint and one free base gives a single exponential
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

lemma ListBound.end_value (e : ListBound A) :
    Tendsto (heat A) atTop (𝓝 (countOne A:ℝ)) := by
  have v (j : Fin d) (_ : j ∈ univ) :
      Tendsto (fun n : ℕ => (A j:ℝ)^n) atTop (𝓝 (if A j = 1 then 1 else 0)) := by
    split
    · next y => simp [y]
    · next y =>
        exact tendsto_pow_atTop_nhds_zero_of_lt_one (A j).prop (NNReal.coe_lt_coe.mpr
          (lt_of_le_of_ne (e.1 _) y))
  rw [countOne,← Finset.sum_boole]
  exact tendsto_finsetSum univ v

lemma unit_count_le (A : Fin d → ℝ≥0) : countOne A ≤ d := by
  simpa only [card_univ,Fintype.card_fin,countOne] using
    card_filter_le (s:=univ) (fun i => A i = 1)

lemma curve_split (A : Fin d → ℝ≥0) (z : ℝ) :
    curve A z = countOne A +
      ∑ i ∈ univ.filter (fun j => ¬ A j = 1), (A i:ℝ)^z := by
  rw [curve,← Finset.sum_filter_add_sum_filter_not univ (fun j => A j = 1)]
  congr 1
  have y := Finset.sum_congr (s₁:=univ.filter (fun j => A j = 1)) (g:=fun _ => (1:ℝ))
    rfl (fun j e => show (A j:ℝ)^z = 1 by rw [(mem_filter.mp e).2]; simp)
  simpa [countOne] using y

lemma curve_single (a : d = s+1) (b : s ≤ countOne A) (z : ℝ) :
    curve A z = s + (curve A 1 - s) ^ z := by
  have y := card_filter_add_card_filter_not (s:=univ) (fun j => A j = 1)
  rw [card_univ,Fintype.card_fin,← countOne] at y
  rw [curve_split,curve_split A 1]
  have w : (univ.filter (fun j => ¬ A j = 1)).card ≤ 1 := by omega
  rcases w.eq_or_lt with t|t
  · obtain ⟨i,e⟩ := card_eq_one.mp t
    rw [show countOne A = s by omega,e,sum_singleton,sum_singleton,rpow_one,
      add_sub_cancel_left]
  · rw [show countOne A = s+1 by omega,card_eq_zero.mp (by omega :
      (univ.filter (fun j => ¬ A j = 1)).card = 0),sum_empty,sum_empty]
    push_cast
    rw [add_zero,add_sub_cancel_left,one_rpow]

#print axioms ListBound.end_value
#print axioms unit_count_le
#print axioms curve_split
#print axioms curve_single

end YMCS.Five.Exterior.Counts.Crossover

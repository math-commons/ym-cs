import CrossoverProfile

/-!
# A plateau at any two positive relative volumes forces a constant integer profile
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

def countOne (A : Fin d → ℝ≥0) := (univ.filter fun j => A j = 1).card

lemma ListBound.decrease (a : ListBound A) (p : 0 < f) (q : f < g) (j : Fin d) :
    (A j:ℝ)^g ≤ (A j:ℝ)^f := by
  rcases (show 0 ≤ (A j:ℝ) from (A j).prop).eq_or_lt with e|e
  · rw [← e,zero_rpow p.ne',zero_rpow (p.trans q).ne']
  exact rpow_le_rpow_of_exponent_ge e (NNReal.coe_le_coe.mpr (a.1 j)) q.le

lemma ListBound.flat (a : ListBound A) (p : 0 < f) (q : f < g) (b : curve A f = curve A g)
    (j : Fin d) : A j = 0 ∨ A j = 1 := by
  have w := (sum_eq_sum_iff_of_le (fun i (_ : i ∈ univ) =>
    a.decrease p q i)).mp b.symm j (mem_univ _)
  by_cases e : A j = 0
  · exact Or.inl e
  refine Or.inr ((a.1 j).eq_or_lt.resolve_right fun t => ?_)
  exact (rpow_lt_rpow_of_exponent_gt (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr e))
    (NNReal.coe_lt_coe.mpr t) q).ne w

lemma flat_value (e : ∀ j, A j = 0 ∨ A j = 1) (p : 0 < z) : curve A z = countOne A := by
  rw [curve,countOne,← Finset.sum_boole]
  refine sum_congr rfl fun j _ => ?_
  rcases e j with t|t <;> simp [t,Real.zero_rpow p.ne']

lemma ListBound.saturated (a : ListBound A) (b : curve A 1 = d) :
    ∀ j, A j = 1 := by
  have t : ∑ j, (A j:ℝ) = ∑ _ : Fin d, (1:ℝ) := by simpa [curve] using b
  exact fun j => NNReal.coe_injective ((sum_eq_sum_iff_of_le
    (fun i (_ : i ∈ univ) => NNReal.coe_le_coe.mpr (a.1 i))).mp t j (mem_univ _))

lemma saturated_value (e : ∀ j, A j = 1) (z : ℝ) : curve A z = d := by simp [curve,e]

#print axioms ListBound.decrease
#print axioms ListBound.flat
#print axioms flat_value
#print axioms ListBound.saturated
#print axioms saturated_value

end YMCS.Five.Exterior.Counts.Crossover

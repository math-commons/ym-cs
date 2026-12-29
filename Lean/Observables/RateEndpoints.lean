import RateObservation

/-!
# A mode visible on a much larger scale must be permanent on the smaller one
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical NNReal ComplexConjugate
namespace YMCS.Marked.Corner.Clover.Rate
open Five.Exterior.Counts.Crossover (Peer Scale bases bases_pos curve series volumeAt Least
  recover_finite monoSum monoSum_eq spectrumSet monoSum_curve multiplicity)
open InfiniteBox
open InfiniteBox.Choice (Probability mixture character)
open InfiniteBox.Selected (Model)
open InfiniteBox.Multiples (Sectors)
open Torus Torus.ShortTrace Torus.ObservationGrid
variable {l d n m k s t : ℕ} {x y z σ : ℝ} {i j : Fin m} {a b : Fin m → ℝ}
variable {α : Type} {φ : Filter α} {V : Ultrafilter α} {G H : α → Mesh 1}
variable {L T U : α → ℕ} {S₀ : Finset ℝ} {c : ℝ → ℝ}

open Five.Exterior.Counts.Crossover (longer)
variable {f : Mesh 1 → ℝ}

variable {G₁ H₁ : α → Mesh 1} {L₁ T₁ : α → ℕ}
variable {p q : ℝ}

lemma Sorted.high (v : Sorted a) :
    Tendsto (fun k : ℕ => ∑ i, (a i)^(k:ℝ)) atTop
      (𝓝 (∑ i, if a i = 1 then (1:ℝ) else 0)) := by
  refine tendsto_finsetSum _ fun i _ => ?_
  by_cases e : a i = 1
  · simp [e]
  simpa only [Real.rpow_natCast,if_neg e] using
    tendsto_pow_atTop_nhds_zero_of_lt_one (v.unit i).1 (lt_of_le_of_ne (v.unit i).2 e)

lemma Sorted.low (_ : Sorted a) :
    Tendsto (fun p : ℝ => ∑ i, (a i)^p) (𝓝[>] 0)
      (𝓝 (∑ i, if a i = 0 then (0:ℝ) else 1)) := by
  refine tendsto_finsetSum _ fun i _ => ?_
  by_cases e : a i = 0
  · simp only [e,if_true]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t p
    exact (Real.zero_rpow (ne_of_gt p)).symm
  simpa only [Real.rpow_zero,if_neg e] using
    ((Real.continuous_const_rpow e).tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))

theorem Sorted.separate (u : Sorted a) (v : Sorted b)
    (e : ∀ p q : ℝ, 0 < p → 0 < q → (∑ i, b i^q) ≤ ∑ i, a i^p) (j : Fin m) :
    a j = 1 ∨ b j = 0 := by
  have x : (∑ i, if b i = 0 then (0:ℝ) else 1) ≤ ∑ i, if a i = 1 then (1:ℝ) else 0 := by
    apply ge_of_tendsto u.high
    filter_upwards [eventually_gt_atTop 0] with n h
    apply le_of_tendsto v.low
    filter_upwards [self_mem_nhdsWithin] with t p
    exact e _ t (Nat.cast_pos.mpr h) p
  by_contra! y
  refine x.not_gt (sum_lt_sum (fun i _ => ?_) ⟨j,mem_univ _,by simp [y.1,y.2]⟩)
  rcases le_total i j with h|h
  · have z := (lt_of_le_of_ne (v.unit j).1 (Ne.symm y.2)).trans_le (v.down h)
    rw [if_neg z.ne']
    split <;> norm_num
  have z := (u.down h).trans_lt (lt_of_le_of_ne (u.unit j).2 y.1)
  rw [if_neg z.ne]
  split <;> norm_num

#print axioms Sorted.high
#print axioms Sorted.low
#print axioms Sorted.separate

end YMCS.Marked.Corner.Clover.Rate

import WardBlocks

namespace YMCS.Ward
open Finset Metric
open SpatialCost AbsoluteSeries RowSubstitution AbsoluteComposition
open scoped Classical
noncomputable section

variable {X J : Type*} [Fintype X] (F : Series X) (A g : X → Series J)

def homogeneous (n : ℕ) (m : X →₀ ℕ) : Series J :=
  if (slots m).card = n then block F A m else 0

def jet (n : ℕ) := ∑' m, homogeneous F A n m

theorem finite (n : ℕ) : HasSum (homogeneous F A n) (jet F A n) := by
  let labels (u : X → Fin (n+1)) : X →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => (u i).val)
  refine (summable_of_ne_finset_zero (s := univ.image labels) ?_).hasSum
  intro m hm
  rw [homogeneous,if_neg]
  intro e
  have h (i : X) : m i < n+1 := by
    rw [← e]
    apply Nat.lt_succ_of_le
    rw [slots,card_sigma]
    simp only [card_range]
    by_cases hi : i ∈ m.support
    · exact single_le_sum (fun j _ => Nat.zero_le (m j)) hi
    · rw [Finsupp.notMem_support_iff.mp hi]; exact Nat.zero_le _
  apply hm
  exact mem_image.mpr ⟨(fun i => ⟨m i,h i⟩),mem_univ _,Finsupp.ext fun _ => rfl⟩

/-- The subtractions act on the full homogeneous parts. They use the
whole gradient, even at distant sites, and no cutoff of its slots. -/
def correction (d : ℕ) (m : X →₀ ℕ) : Series J :=
  homogeneous F g (d-1) m + if d = 4 then
    homogeneous F A 2 m - homogeneous F (fun i => A i - g i) 2 m else 0

structure Laws (d : ℕ) : Prop where
  shape : d = 3 ∨ d = 4
  start : ∀ m : X →₀ ℕ, (slots m).card < 2 → entry m F = 0
  pure : jet F g (d-1) = 0
  mixed : d = 4 → jet F A 2 = jet F (fun i => A i - g i) 2

theorem cancel {d : ℕ} (law : Laws F A g d) : HasSum (correction F A g d) 0 := by
  have first := finite F g (d-1)
  rw [law.pure] at first
  unfold correction
  by_cases hd : d = 4
  · have second := (finite F A 2).sub (finite F (fun i => A i-g i) 2)
    rw [law.mixed hd,sub_self] at second
    simpa only [hd,if_true,add_zero] using first.add second
  · simpa only [if_neg hd,add_zero] using first

end
end YMCS.Ward

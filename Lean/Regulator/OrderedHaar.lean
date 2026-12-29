import HaarPivot
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
variable {M : Shape}

variable {I J L : Type} [Fintype J] [LinearOrder L]

structure Order (f : I → (J → SU) → ℝ) (p : I → J) (r : I → L) (c : ℝ) : Prop where
  measurable : ∀ i, Measurable (f i)
  range : ∀ i x, f i x ∈ Set.Icc (0:ℝ) 1
  average : ∀ i x, (∫ z, f i (hit (p i) z x) ∂haar) = c
  leave : ∀ i j, j ≠ i → r j ≤ r i → ∀ z x, f j (hit (p i) z x) = f j x

variable {f : I → (J → SU) → ℝ} {p : I → J} {r : I → L} {c : ℝ}

theorem product (h : Order f p r c) (A : Finset I) :
    (∫ U, ∏ i ∈ A, f i U ∂law J) = c^A.card := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with e|e
    · simp [e]
    obtain ⟨i,a,k⟩ := A.exists_max_image r e
    have m : Measurable (fun U => ∏ i ∈ A, f i U) :=
      Finset.measurable_prod _ (fun i _ => h.measurable i)
    have v (U : J → SU) : (∏ i ∈ A, f i U) ∈ Set.Icc (0:ℝ) 1 :=
      ⟨prod_nonneg (fun i _ => (h.range i U).1),
        prod_le_one (fun i _ => (h.range i U).1) (fun i _ => (h.range i U).2)⟩
    rw [integrate_hit (p i) m v]
    have u (U : J → SU) :
        (∫ z, ∏ j ∈ A, f j (hit (p i) z U) ∂haar) = c * ∏ j ∈ A.erase i, f j U := by
      have g (z : SU) : (∏ j ∈ A, f j (hit (p i) z U)) =
          f i (hit (p i) z U) * ∏ j ∈ A.erase i, f j U := by
        rw [← mul_prod_erase A (fun j => f j (hit (p i) z U)) a]
        congr 1
        refine prod_congr rfl fun j hj => ?_
        exact h.leave i j (mem_erase.mp hj).1 (k j (mem_erase.mp hj).2) z U
      simp_rw [g]
      rw [integral_mul_const,h.average]
    simp_rw [u]
    rw [integral_const_mul,ih (A.erase i) (erase_ssubset a),← pow_succ',
      card_erase_add_one a]

end
end YMCS.Torus.Vacuum.Forest

import CoreScalar
set_option autoImplicit false
open Finset Filter
open scoped Topology Classical
namespace YMCS.FixedSeries
noncomputable section
open AbsoluteSeries AbsoluteComposition Ward
variable {X : Type*} [Fintype X] {F : Series X} {u : X → ℝ} {c K : ℝ}
variable {ι : Type*} {L : Filter ι}

variable {Z : ι → Series X}

theorem Tested.settle [L.NeBot] (v : Tested Z L) (b : ∀ᶠ i in L, ‖Z i‖ ≤ K)
    (p : 0 ≤ c) (q : c < 1) (h : ∀ i, |u i| ≤ c) :
    ∃ y, Tendsto (fun i => Scalar.value (Z i) u - Scalar.value (Z i) 0) L (𝓝 y) := by
  choose y w using fun j => v.finite_sum j u
  have a := FixedGrid.from_reduced (δ := fun j => 2*K*c^j)
    (v := fun j i => cut j (Z i) u - cut j (Z i) 0)
    (u := fun i => Scalar.value (Z i) u - Scalar.value (Z i) 0)
    (Eventually.of_forall (fun j => b.mono (fun i e => error p q.le h j e)))
    (Eventually.of_forall w)
  have z := (tendsto_pow_atTop_nhds_zero_of_lt_one p q).const_mul (2*K)
  have d : Tendsto (fun j : ℕ => 2*K*c^j + 1 / ((j:ℝ)+1)) atTop (𝓝 0) := by
    simpa using z.add tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨v,_,f⟩ := FixedGrid.fixed_grid_limit d a
  exact ⟨v,f⟩

end
end YMCS.FixedSeries

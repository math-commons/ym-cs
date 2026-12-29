import ShortError
set_option autoImplicit false
open Finset Filter Real
open scoped Topology Classical
namespace YMCS.Torus.ShortTrace
noncomputable section
variable {n m q u k i j : ℕ} {x : ℝ} {f : ℕ → ℝ}

variable {ι : Type*} {G : Filter ι} {z : ι → ℕ → ℝ}

lemma truncate_tendsto
    (h : ∀ j, q ≤ j → j ≤ q+2*k → Tendsto (fun i => z i j) G (𝓝 (f j))) :
    Tendsto (fun i => truncate (z i) q k) G (𝓝 (truncate f q k)) := by
  unfold truncate
  apply tendsto_finsetSum
  intro m _
  by_cases e : m ≤ 2*k
  · simp only [if_pos e]
    apply Tendsto.mul_const
    unfold delta
    apply tendsto_finsetSum
    intro j a
    have b := mem_range.mp a
    exact ((h (q+j) (by omega) (by omega)).mul_const _).mul_const _
  simp only [if_neg e]
  exact tendsto_const_nhds

end
end YMCS.Torus.ShortTrace

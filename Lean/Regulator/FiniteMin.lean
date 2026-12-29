import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Linarith

open Filter Topology
namespace YMCS.FiniteMin
noncomputable section
open scoped Classical
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]


/-- A sequence test for first variations. Repeated parameters may select
different inputs. The reindexing below chooses just one per parameter,
and escapes every finite set. The resulting graph only needs a
derivative at zero. -/
theorem graph (t : ℕ → ℝ) (ht : Tendsto t atTop (𝓝 0)) (hne : ∀ n, t n ≠ 0)
    (x : ℕ → E) (v : E)
    (hd : Tendsto (fun n => (t n)⁻¹ • x n) atTop (𝓝 v)) :
    ∃ (g : ℝ → E) (σ : ℕ → ℕ), g 0 = 0 ∧ HasDerivAt g v 0 ∧
      Tendsto σ atTop atTop ∧ (∀ n, t (σ n) = t n) ∧ ∀ n, g (t n) = x (σ n) := by
  let pick (s : ℝ) := if h : ∃ n, t n = s then h.choose else 0
  have rep {s} (h : ∃ n, t n = s) : t (pick s) = s := by
    simp only [pick, dif_pos h]
    exact h.choose_spec
  have tail (N : ℕ) : ∀ᶠ s in 𝓝 (0:ℝ), ∀ n, t n = s → N ≤ n := by
    induction N with
    | zero => exact Eventually.of_forall (fun _ _ _ => Nat.zero_le _)
    | succ N ih =>
      filter_upwards [ih, tendsto_id.eventually_ne (hne N).symm] with s h hs n en
      exact Nat.lt_of_le_of_ne (h n en) (fun e => hs (en.symm.trans (congrArg t e.symm)))
  let g (s : ℝ) := if ∃ n, t n = s then x (pick s) else s • v
  have gz : g 0 = 0 := by
    simp [g, show ¬∃ n, t n = 0 from not_exists.mpr hne]
  refine ⟨g, fun n => pick (t n), gz, ?_, ?_, fun n => rep ⟨n,rfl⟩, ?_⟩
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    apply tendsto_iff_forall_eventually_mem.mpr
    intro s hs
    obtain ⟨N,hN⟩ := eventually_atTop.1 (hd.eventually hs)
    filter_upwards [(tail N).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
      with r h hr
    simp only [zero_add, gz, sub_zero]
    by_cases e : ∃ n, t n = r
    · have ee := hN (pick r) (h _ (rep e))
      rw [rep e] at ee
      simp only [g, if_pos e]
      exact ee
    · have ne : r ≠ 0 := hr
      simp only [g, if_neg e, inv_smul_smul₀ ne]
      exact mem_of_mem_nhds hs
  · apply tendsto_atTop.2
    intro N
    filter_upwards [ht.eventually (tail N)] with n h using h _ (rep ⟨n,rfl⟩)
  · intro n
    simp [g, show ∃ i, t i = t n from ⟨n,rfl⟩]

end
end YMCS.FiniteMin

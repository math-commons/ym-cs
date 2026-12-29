import FirstCommonDisk

open Filter Finset Topology
open scoped Classical
namespace YMCS.ClassicalTail
noncomputable section
open AbsoluteSeries AbsoluteComposition SpatialCost RowSubstitution Evaluation Degrees ImplicitRows
variable {I J Y : Type} [PseudoMetricSpace Y] [Finite Y]
    (p : I → Y) (q : J → Y) {r : ℝ} (hr : 0 ≤ r)
    {d K C ρ ε : ℝ}


lemma dilate_law (h : 0 ≤ d) (u : d ≤ 1) (F : Series I) (T : I → Series J) :
    subst F (d • T) = subst (dilate d F) T := by
  apply tsum_congr
  intro m
  rw [Ward.block_scale,block,block,dilate,twist_entry (fun n => fit_power n h u),← smul_mul_assoc]
  have e (a : ℝ) (c : ℂ) : a • atom (0:J →₀ ℕ) c = atom 0 ((a:ℂ)*c) := by
    rw [atom,atom,← UniformSpace.Completion.coe_smul]
    congr 1
    rw [AddMonoidAlgebra.smul_single,Complex.real_smul]
  rw [e]
  rfl

lemma divided {T : I → Series J} (s : 0 < d) (b : Rows p q hr K T) :
    Rows p q hr (d⁻¹*K) (d⁻¹ • T) := by
  intro i
  rw [Pi.smul_apply,scaleCost,abs_of_pos (inv_pos.mpr s)]
  exact mul_le_mul_of_nonneg_left (b i) (inv_pos.mpr s).le

theorem gain {Z : Type} [PseudoMetricSpace Z] [Finite Z] (a : I → Z) {μ : ℝ} (h : 0 ≤ μ)
    (π : Z → Y) (x : Z) (f : ∀ i j, r * dist (π i) (π j) ≤ μ * dist i j)
    (F : Series I) {T : I → Series J} (s : 0 < d) (u : d ≤ 1)
    (b : Rows (π ∘ a) q hr d T) (n : ℕ) :
    cost (w q hr {π x}) (subst (fromDegree n F) T) ≤ d^n * cost (w a h {x}) F := by
  have v : Rows (π ∘ a) q hr 1 (d⁻¹ • T) := by
    simpa only [inv_mul_cancel₀ s.ne'] using divided _ _ hr s b
  have e := move q hr a h {x} π (dilate d (fromDegree n F)) (d⁻¹ • T) f v
  rw [Set.image_singleton,← dilate_law s.le u,smul_inv_smul₀ s.ne'] at e
  exact e.trans (dilate_cost s.le u _ _ _)

end
end YMCS.ClassicalTail

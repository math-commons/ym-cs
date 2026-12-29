import PackAxial
/-!
# Conditional gap from a bounded octet and collinear second and fourth moments
-/
set_option autoImplicit false
noncomputable section
open Filter Real Finset
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.Packing
variable {α : Type} {U : Filter α} {P C K : ℝ} {D : α → ℝ} {H Y : ℕ → α → ℝ}
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong
open InfiniteBox.FiniteRead.Fusion.Strong.Eight
variable {l r : ℕ} {c : Free.Span} {d g : α → ℝ} {f : ℕ → α → ℝ}

theorem octet {u : ℝ} (a : 0 < u) (k : 0 < K)
    (q : Tendsto (fun x => d x ^ 6 * g x) U (𝓝 u))
    (h : ∀ᶠ x in U, 0 < d x ∧ d x < c.size/2 ∧
      d x ^ 24 * ‖Free.free_octet l (probe01 (d x)) c‖ ≤ K^4) :
    SourceBound U l c d g (K/(u/2)) := by
  refine ⟨by positivity,?_⟩
  filter_upwards [h,q.eventually (lt_mem_nhds (half_lt_self a))] with x t v
  obtain ⟨p,e,w⟩ := t
  change u/2 < d x ^ 6 * g x at v
  have y : 0 < g x := pos_of_mul_pos_right (lt_trans (half_pos a) v) (by positivity)
  have b : d x ^ 6 * Eight.source l c (probe01 (d x)) ≤ K := by
    have z : 0 ≤ Eight.source l c (probe01 (d x)) := Real.sqrt_nonneg _
    apply (pow_le_pow_iff_left₀ (mul_nonneg (by positivity) z) k.le
      (by decide : 4 ≠ 0)).mp
    rw [mul_pow,← pow_mul,source_four]
    exact w
  refine ⟨p,e,y,?_⟩
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < d x ^ 6)).mp
  calc
    _ ≤ K := b
    _ = K/(u/2) * (u/2) := (div_mul_cancel₀ K (by positivity : u/2 ≠ 0)).symm
    _ ≤ K/(u/2) * (d x ^ 6 * g x) := mul_le_mul_of_nonneg_left v.le (by positivity)
    _ = _ := by ring

theorem fixed_shapes [U.NeBot] {u : ℝ} (a : 0 < u) (k : 0 < K)
    (q : Tendsto (fun x => d x ^ 6 * g x) U (𝓝 u))
    (b : ∀ m, Tendsto (fun x => d x ^ 12 * f m x) U (𝓝 (u^2 * wick m)))
    (h : ∀ᶠ x in U, 0 < d x ∧ d x < c.size/2 ∧
      d x ^ 24 * ‖Free.free_octet l (probe01 (d x)) c‖ ≤ K^4)
    (o : Axial U (H 0) (fun m x => f m x / g x ^ 2))
    (p : ∃ᶠ n in atTop, Lift U l d g H n)
    (s : ThermalBound.Scalar l r) : FiveBox.GapAt l r :=
  gap (octet a k q h) p (o.limit fun m => ratio_limit a q (b m)) s

#print axioms octet
#print axioms fixed_shapes
end YMCS.Marked.FiniteLevel.Packing

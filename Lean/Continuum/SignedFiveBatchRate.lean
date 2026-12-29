import SignedFiveBatch
/-! No minimum distance between fine marks, outgoing faces, or between the two families. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}

open Torus.Vacuum.Forest Torus.Vacuum.Slice
open Torus.Vacuum.Colour YMCS.LatticePaths
open YMCS.TreeQuotient (segment rev)
open scoped Matrix.Norms.L2Operator
variable {M : Shape} {l : ℕ+} {v ρ : ℝ} {R : ℕ}
variable {s t : ℝ} {f : Comparison.Test M} {x : Site M}
variable {τ : ℝ}
variable {n : ℕ} {B u : ℝ} {y : Fin m → Site M} {P : Fin m → Comparison.Test M}
variable {A : Fin n → Field (Cells.fine l M) → ℂ} {z : Fin n → Site (Cells.fine l M)}

def Batch (l : ℕ+) (τ : ℝ) (k : ℤ) (n m j : ℕ) (q : Mesh 1) (M : Shape) :=
  ∀ (A : Fin n → Field (Cells.fine l M) → ℂ) (z : Fin n → Site (Cells.fine l M)),
    (∀ i, Box (spanFine l) (shiftedTo (z i) (A i))) →
    ∀ (P : Fin m → Comparison.Test M) (y : Fin m → Site M),
      (∀ i, Facial (y i) (P i)) → ∀ i : Fin m,
      Forces (y i) (MarkFlow.radius (cooling l q)) (P i) →
        ‖outgoing (beta 1 q.a) k (cooling l q/τ) (testProduct P) (productAt A)‖ ≤ q.a^(j+1)

theorem batch_rate (k : ℤ) (h : L ∈ sizes) (l : ℕ+) (p : 0 < τ) (n : ℕ) (w : 0 < m)
    (j : ℕ) : ∀ᶠ q : Mesh 1 in approach thermalNode L, ∀ M : Shape, q.sides = Cells.fine l M →
      Batch l τ k n m j q M := by
  have r : 0 < n+m := by omega
  obtain ⟨B,b,g⟩ := wide_products (spanFine l) k h r
  have t := (spacing L).const_mul (1+baseBound (n+m) B)
  rw [mul_zero] at t
  have b₀ : 0 < (l.val:ℝ) := by positivity
  have z₀ := price_drop b₀ (portion_pos l) r B (j+1+1)
  filter_upwards [g,noise_rate L l p (j+1+1),t.eventually (gt_mem_nhds zero_lt_one),
    (large_beta (r:=id) (spacing L)).eventually z₀] with q a d u c M e A z b₁ P y v i f
  rw [e] at a
  have g₀ : 0 < cooling l q := div_pos (beta_pos q) b₀
  refine (batch_bound a b₁ v i (MarkFlow.radius_nn g₀) f (div_pos g₀ p).le).trans ?_
  have s := c _ le_rfl
  have o := q.pos
  rw [id_eq,show 4/beta 1 q.a = q.a by rw [beta,mul_one]; field_simp] at s
  have a₀ := base_ge (n+m) b.le
  have y₀ : 1 ≤ (↑(n+m:ℕ):ℝ) := by exact_mod_cast r
  have t₀ : jointPrice (n+m) B (beta 1 q.a) (portion l*MarkFlow.radius (cooling l q))
      ≤ q.a^(j+1+1) := (le_mul_of_one_le_left (by unfold jointPrice; positivity) y₀).trans s
  refine (add_le_add t₀ (mul_le_mul_of_nonneg_right (d M e) (zero_le_one.trans a₀))).trans ?_
  rw [pow_succ _ (j+1)]
  linarith only [mul_le_mul_of_nonneg_right u.le (pow_pos o (j+1)).le]

end YMCS.Marked.Shell.LocalPhase
end

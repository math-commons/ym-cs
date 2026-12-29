import SignedFiveBasis
/-! Signed concentration for all placements and any fixed number and size of patches. -/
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

variable {n i : ℕ} {v u B C δ : ℝ} {f : Probe}
variable {x : Fin n → Site N} {s : Fin n → Probe} {t : Fin n → ℝ}
variable {A : Fin n → Field N → ℂ}
variable {b : ℕ}
lemma wide_product (q : jointAt (gridSize r n) β k n i N B) (w : 0 < n)
    (e : ∀ d, (gridSize r n+1)*Unpaired.reserve (gridSize r n) i ≤ (N d).val) (b : ∀ d, r+1 ≤ (N d).val)
    (x : Fin n → Site N) (l : ∀ j, 0 ≤ t j)
    (h : ∀ j, Box r (A j)) (a : ∀ j, Rare r (t j) (A j)) :
    ‖expectation β k (scatter x A)‖ ≤
      4^n * Real.exp (n*B - β*((∑ j, t j)/n)/16) := by
  rw [factor_parts h,← blend_norm,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun y _ => ?_)
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left (pitch_bound r q w x e l
    (fun j => mask_local (h j) (y j)) ?_) (norm_nonneg _)
  intro j
  have z : r ≤ radius (gridSize r n) := by
    have d : r ≤ gridSize r n := by
      rw [gridSize,Nat.mul_comm]
      exact grid_ge n r
    unfold radius Unpaired.width
    omega
  exact mask_spends b ((h j).grow z) (a j) (y j) i

def WideProducts (r : ℕ) (β : ℝ) (k : ℤ) (N : Shape) (n : ℕ) (B : ℝ) :=
  ∀ (x : Fin n → Site N) (A : Fin n → Field N → ℂ), (∀ j, Box r (A j)) →
    ∀ t : Fin n → ℝ, (∀ j, 0 ≤ t j) → (∀ j, Rare r (t j) (A j)) →
      ‖expectation β k (scatter x A)‖ ≤
        4^n * Real.exp (n*B - β*((∑ j, t j)/n)/16)

theorem wide_products (r : ℕ) (k : ℤ) (h : L ∈ sizes) (w : 0 < n) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ o : Mesh 1 in approach thermalNode L,
      WideProducts r (beta 1 o.a) k o.sides n B := by
  obtain ⟨δ,t,u⟩ := plenty h (gridSize r n)
  obtain ⟨B,b,q⟩ := spread_grid k h t (gridSize r n) n
  refine ⟨B,b,?_⟩
  filter_upwards [u,q,all_fit h (fit_fixed L (r+1))] with o e a z x A f t l r
  exact wide_product a w e z x l f r


end YMCS.Marked.Shell.LocalPhase
end

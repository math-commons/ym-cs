import TorusStressOrdered
/-! The uniform summable tail begins at power two. The first moment is deliberately excluded. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Stress
open Torus Torus.Rigid Torus.ObservationGrid Torus.ShortTrace
open Stencil Replicas
variable {L : Period} {P : Period → ℝ} {k : ℤ}
variable {D : Five.Box} {t x y z u v a b : ℝ}
variable {ι : Type*} {l : Filter ι} {f g : ℝ → ℝ}

open Five.Exterior Real
variable {X : ℕ → ℝ} {i j d : ℕ} {μ c C : ℝ}
variable {Z W : ℕ → ℕ → ℝ} {φ : ℕ → ℕ} {z : ℕ → ℝ} {n : ℕ}

lemma square_envelope (a : Padded z X) (u : z 1 ≤ C) (e : 2 ≤ n) (j : ℕ) :
    ‖X j ^ n‖ ≤ envelope C j * C^(n-2) := by
  have r := a.1 j
  have s := (padded_ceiling a j).trans u
  have y := (rank_bound a.1 a.2.1 (padded_linear a) j).trans
    (div_le_div_of_nonneg_right u (by positivity))
  rw [Real.norm_of_nonneg (pow_nonneg r _)]
  calc
    _ = X j ^ 2 * X j ^ (n-2) := by rw [← pow_add,Nat.add_sub_of_le e]
    _ ≤ _ := mul_le_mul (pow_le_pow_left₀ r y 2) (pow_le_pow_left₀ r s _)
      (pow_nonneg r _) (sq_nonneg _)

lemma moment_pass (a : ∀ j, Padded (Z j) (W j)) (u : ∀ j, Z j 1 ≤ C)
    (m : StrictMono φ) (b : ∀ j, Tendsto (fun i => W (φ i) j) atTop (𝓝 (X j)))
    (p : 2 ≤ n) (v : Tendsto (fun i => Z i n) atTop (𝓝 x)) :
    HasSum (fun j => X j ^ n) x := by
  have r := (@price_rank C).mul_right (C^(n-2))
  have d (j : ℕ) := (b j).pow n
  have s : Summable (fun j => X j ^ n) := Summable.of_norm_bounded r
    (fun j => le_of_tendsto (d j).norm
      (.of_forall fun i => square_envelope (a (φ i)) (u _) p j))
  have w := tendsto_tsum_of_dominated_convergence r d
    (.of_forall fun i j => square_envelope (a (φ i)) (u _) p j)
  have k := (v.comp m.tendsto_atTop).congr
    (f₂:=fun i => ∑' j, W (φ i) j ^ n) fun i =>
      ((a (φ i)).2.2 n (by omega)).tsum_eq.symm
  exact (tendsto_nhds_unique w k) ▸ s.hasSum

end YMCS.Marked.Stress
end

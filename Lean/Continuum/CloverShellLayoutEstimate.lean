import CloverShellLayoutMass
/-! An unconditional physical error bound at every separated continuum sample. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Bridge.Chart
namespace Unpaired
variable {ι : Type*} {F : Filter ι} {o : ι → Mesh 1}
variable {r i : ℕ} {L : Period} {δ : ℝ}
variable {s m d b j : ℕ} {B C D t u v : ℝ} {f : Probe}
variable {P : Probe → ℕ → ℝ → Prop}

theorem separated_estimates (k : ℤ) {X : Samples n} (h : X ∈ separated n) (w : 0 < n) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ q : Observation 1 n in approach fieldNode X,
      ∀ p : Fin n → Label, q.grid.a^(3*n) * ‖localRead k p q‖ ≤ D ∧
        ‖localRead k p q - reducedWord k p q‖ ≤ D*q.grid.a := by
  obtain ⟨D,u,v⟩ := separated_decay k h w
  refine ⟨D,u,?_⟩
  filter_upwards [v] with q a p
  have b := (beta_pos q.grid).le
  have z := (a.2 p).size a.1 b
  have y := (a.2 p).error a.1 b (ceilingAt q.grid.a n)
  rw [cutoff_exact q.grid.pos,pow_succ] at y
  rw [← array_local,array_raw,avg_div]
  constructor
  · rw [norm_div,norm_pow,Complex.norm_real,Real.norm_of_nonneg q.grid.pos.le,
      mul_div_cancel₀ _ (pow_pos q.grid.pos _).ne']
    exact z
  rw [reducedWord,← sub_div,norm_div,norm_pow,Complex.norm_real,
    Real.norm_of_nonneg q.grid.pos.le,div_le_iff₀ (pow_pos q.grid.pos _)]
  exact y.trans_eq (by ring)

theorem separated_difference (k : ℤ) {X : Samples n} (h : X ∈ separated n)
    (w : 0 < n) (p : Fin n → Label) :
    Tendsto (fun q => localRead k p q - reducedWord k p q) (approach fieldNode X) (𝓝 0) := by
  obtain ⟨D,_,v⟩ := separated_estimates k h w
  have t := ((spacing _).comp (grid_tends X)).const_mul D
  rw [mul_zero] at t
  exact squeeze_zero_norm' (v.mono fun _ a => (a p).2) t

end Unpaired

end YMCS.Marked.Shell
end

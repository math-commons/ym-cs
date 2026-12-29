import CloverShellLayoutGroupedSum
/-! Unscaled signed centered products are uniformly bounded, even for repeated sites. The modulus follows signed averaging. -/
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

def SignedCap (k : ℤ) (q : Mesh 1) (n : ℕ) (C : ℝ) :=
  ∀ (p : Fin n → Label) (x : Fin n → Site q.sides),
    ‖expectation (beta 1 q.a) k (rawArray k q p x)‖ ≤ C

theorem all_signed (k : ℤ) (h : L ∈ sizes) (w : 0 < n) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : Mesh 1 in approach thermalNode L, SignedCap k q n C := by
  obtain ⟨δ,t,u⟩ := plenty h n
  obtain ⟨B,_,v⟩ := group_hot k h t n
  obtain ⟨D,z⟩ := band_cap k h
  have := groupBudget_pos w
  have := amplitude_pos D
  refine ⟨(groupBudget n+amplitude D)^n * Real.exp (n*B),by positivity,?_⟩
  filter_upwards [u,v,z] with q l y a p x
  exact group_average (beta_pos q) y (blocks_pos δ q) w p x l (centerList k q p x)
    (fun _ => mean_bound (beta_pos q).le a _ _) a.1

theorem all_local (k : ℤ) (h : L ∈ sizes) (w : 0 < n) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : Mesh 1 in approach thermalNode L, ∀ o : Observation 1 n,
      o.grid = q → ∀ p : Fin n → Label, o.grid.a^(3*n) * ‖localRead k p o‖ ≤ C := by
  obtain ⟨C,c,v⟩ := all_signed k h w
  refine ⟨C,c,?_⟩
  filter_upwards [v] with q y o a p
  subst q
  rw [← array_local,array_raw,avg_div,norm_div,norm_pow,Complex.norm_real,
    Real.norm_of_nonneg o.grid.pos.le,mul_div_cancel₀ _ (pow_pos o.grid.pos _).ne']
  exact y p _

end Unpaired

end YMCS.Marked.Shell
end

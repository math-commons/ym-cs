import DeckMinimum
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
open Colour Real Comparison
variable {M N : Shape} {F : Field M → ℝ} {B r C c d u D t : ℝ}
variable {W : Laws N} {X Y : Laws M}
variable {f : Test M} {S T A z R : ℝ}
open Prediction Cells Schur.Estimate LatticePaths
variable {l : ℕ+} {s ρ τ : ℝ} {k : ℤ} {n : ℕ}
variable {I J : Laws (fine l M)}
variable {H K γ : ℝ} {M' N' : Shape} {W' : Laws N'} {X' Y' : Laws M'}

open scoped Matrix.Norms.L2Operator
open WilsonFree
namespace Repeated
variable {ε : ℝ} {U : Field M} {V : Field N} {x : Site M} {y : Site N} {m : ℕ}

open YMCS.HighForm

variable (a : Double M N)
  {β : ℝ} {A₀ : Field (fine l M) → ℝ} {D₀ : Field (fine l N) → ℝ}
  {C₀ : Schur.Cov (fine l M)} {C₁ : Schur.Cov (fine l N)}
  (B₀ : Branch l M β τ A₀) (B₁ : Branch l N β τ D₀)


/-- A minimizing field on the double over a periodic input is fixed
by the deck involution. Descend it and compare the two minima. -/
theorem Double.stationary_copy (f : (a.finer l).restricts A₀ D₀)
    (g : (a.finer l).invariant D₀)
    (r : Solved τ (fine l M) β C₀ A₀)
    (s : Solved τ (fine l N) β C₁ D₀) (ht : 0 < τ) :
    ∀ᶠ V in 𝓝 (1:Field M), B₁.center (a.copy V) = (a.finer l).copy (B₀.center V) ∧
      B₁.output (a.copy V) = 2*B₀.output V := by
  have u := center_tends B₀
  have v := (center_tends B₁).comp a.copy_limit
  have d := (a.finer l).lower_limit.comp v
  have j := a.charge_copy (β := β) (τ := τ) f
  filter_upwards [minimum B₀ r ht tendsto_id d,
    minimum B₁ s ht a.copy_limit ((a.finer l).copy_limit.comp u),
    a.copy_limit.eventually (a.stationary_turn B₁ g s ht),center_tree B₀,
    a.copy_limit.eventually (center_tree B₁),u.eventually j,d.eventually j]
    with V y z e h k w q
  simp only [Function.comp_apply,id_eq,a.roll_copy] at y z e q
  have b₁ := e.1.symm
  have t₁ := (y (a.down_tree _ k b₁)).1
  have t₂ := z (a.onTree _ h)
  rw [w] at t₂
  have q₁ := q V
  rw [(a.finer l).fixed_lower _ b₁] at q₁
  have h₁ : 2*B₀.output V ≤ B₁.output (a.copy V) :=
    (mul_le_mul_of_nonneg_left t₁ (by norm_num : (0:ℝ) ≤ 2)).trans_eq q₁.symm
  exact ⟨(t₂.2 h₁).symm,le_antisymm t₂.1 h₁⟩

end Repeated

end
end YMCS.Torus.Vacuum.Forest

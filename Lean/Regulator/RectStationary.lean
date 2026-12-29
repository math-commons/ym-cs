import RectMinimum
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

variable (a : Rect M N)
  {β : ℝ} {A₀ : Field (fine l M) → ℝ} {D₀ : Field (fine l N) → ℝ}
  {C₀ : Schur.Cov (fine l M)} {C₁ : Schur.Cov (fine l N)}
  (B₀ : Branch l M β τ A₀) (B₁ : Branch l N β τ D₀)


/-- Uniqueness of the minimizing germ gives descent through the entire
fiber. Intersect the neighborhoods for the finitely many translations
before applying the lower minimum. -/
theorem Rect.stationary_copy (f : (a.finer l).restricts A₀ D₀)
    (g : (a.finer l).periodic D₀)
    (r : Solved τ (fine l M) β C₀ A₀)
    (s : Solved τ (fine l N) β C₁ D₀) (ht : 0 < τ) :
    ∀ᶠ V in 𝓝 (1:Field M), B₁.center (a.copy V) = (a.finer l).copy (B₀.center V) ∧
      B₁.output (a.copy V) = a.degree*B₀.output V := by
  have u := center_tends B₀
  have v := (center_tends B₁).comp a.copy_limit
  have d := (a.finer l).lower_limit.comp v
  have j := a.charge_copy (β := β) (τ := τ) f
  have q : ∀ᶠ V in 𝓝 (1:Field M), ∀ w : Translation a,
      (w.finer l).roll (B₁.center (a.copy V)) = B₁.center (a.copy V) := by
    apply eventually_all.mpr
    intro w
    filter_upwards [a.copy_limit.eventually (w.stationary_turn B₁ g s ht)] with V h
    simpa only [w.roll_copy] using h.1.symm
  filter_upwards [minimum B₀ r ht tendsto_id d,
    minimum B₁ s ht a.copy_limit ((a.finer l).copy_limit.comp u),
    q,center_tree B₀,
    a.copy_limit.eventually (center_tree B₁),u.eventually j,d.eventually j]
    with V y z b₁ h k w q₀
  simp only [Function.comp_apply,id_eq] at y z q₀
  have t₁ := (y (a.down_tree _ k b₁)).1
  have t₂ := z (a.onTree _ h)
  rw [w] at t₂
  have q₁ := q₀ V
  rw [a.fixed_lower _ b₁] at q₁
  have h₁ : a.degree*B₀.output V ≤ B₁.output (a.copy V) :=
    (mul_le_mul_of_nonneg_left t₁ a.real_pos.le).trans_eq q₁.symm
  exact ⟨(t₂.2 h₁).symm,le_antisymm t₂.1 h₁⟩

end Repeated

end
end YMCS.Torus.Vacuum.Forest

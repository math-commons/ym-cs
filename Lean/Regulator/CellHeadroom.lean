import CellScale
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

variable {m : ℕ}


theorem paid (hl : 32 ≤ l.val) (ht : 0 < t) (hτ : 0 < τ) (hh : 1 ≤ H)
    (D K C : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ 11*log l.val ≤ A ∧
      ∀ B, τ ≤ B → 1 ≤ B → ∀ r : ℝ, 0 < r → A+11*log B ≤ unitRate t τ*r*B →
        RoundBudget H C D K t r (unitRate t τ*r) B ∧
        LossStep l τ r (unitRate t τ*r) B := by
  obtain ⟨E,g,w⟩ := uniform_noise
  let P := log (4*(l.val:ℝ)^3+3*E)
  let A := max 0 (max (11*log l.val) (max (padding H C D K) P))
  have u : 0 ≤ A := le_max_left _ _
  have v : 11*log l.val ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have q : max (padding H C D K) P ≤ A :=
    (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨A,u,v,?_⟩
  intro B b₀ b r hr a
  have j := mul_pos (unit_pos ht hτ) hr
  have l' : 32 ≤ (l.val:ℝ) := by exact_mod_cast hl
  have f : P ≤ 8*(unitRate t τ*r)*B := by
    have d := mul_pos j (zero_lt_one.trans_le b)
    linarith only [(le_max_right _ _).trans q,log_nonneg b,a,d]
  exact ⟨round_paid hh b j (price_lines hr).1
    ((add_le_add ((le_max_left _ _).trans q) le_rfl).trans a),
    loss_paid l' hτ j (price_lines hr).2 g w b₀ f⟩

end
end YMCS.Torus.Vacuum.Forest

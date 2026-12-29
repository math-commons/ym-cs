import CellHeadroom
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


/-- A single lower coupling threshold works for all depths, periods
and face thresholds. At the smaller face thresholds the estimate
is applied only when the exponent pays the reference-box cost. -/
theorem flexible_rounds (hl : 32 ≤ l.val) (ht : 0 < t) (hτ : 0 < τ) (hh : 1 ≤ H)
    (y : Prices c D) (z : 0 ≤ C)
    (data : ∀ᶠ B : ℝ in atTop, ∀ n, ∀ r ≤ R,
      TwoSamples l τ r r k m n B C c t H K) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ B : ℝ in atTop, 1 ≤ B ∧
      ∀ n : ℕ, ∀ r : ℝ, 0 < r → r ≤ R → A+11*log B ≤ unitRate t τ*r*B →
        FaceRound l τ r r k m n (unitRate t τ*r) B := by
  obtain ⟨A,a,f,h⟩ := paid hl ht hτ hh D K C
  obtain ⟨B₀,w⟩ := eventually_atTop.1
    (data.and ((eventually_ge_atTop τ).and (eventually_ge_atTop (1:ℝ))))
  have i : 2 ≤ (l.val:ℝ) := by exact_mod_cast (show 2 ≤ l.val by omega)
  have step (n : ℕ) : ∀ B ≥ B₀, ∀ r : ℝ, 0 < r → r ≤ R → A+11*log B ≤ unitRate t τ*r*B →
      FaceRound l τ r r k m n (unitRate t τ*r) B := by
    induction n with
    | zero =>
      intro B g r p q u
      obtain ⟨x,b₀,b⟩ := w B g
      exact round_at (by omega : 2 ≤ l.val) p.le y ht.le z (x 0 r q) (h B b₀ b r p u).1
        (h B b₀ b r p u).2 (fun _ e => by omega)
    | succ n ih =>
      intro B g r p q u
      obtain ⟨x,b₀,b⟩ := w B g
      refine round_at (by omega : 2 ≤ l.val) p.le y ht.le z (x _ r q) (h B b₀ b r p u).1
        (h B b₀ b r p u).2 ?_
      rintro j e
      obtain rfl := Nat.succ.inj e
      exact ih _ (g.trans (le_mul_of_one_le_left (by linarith) (by linarith))) r p q
        (pays_next i b f u)
  exact ⟨A,a,(eventually_ge_atTop B₀).mono fun B b => ⟨(w _ b).2.2,fun n => step n B b⟩⟩

end
end YMCS.Torus.Vacuum.Forest

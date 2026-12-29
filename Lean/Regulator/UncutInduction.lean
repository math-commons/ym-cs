import UncutReflection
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

/-- Target at every depth. Includes the mass discarded through *all*
preceding integrations in addition to the unrestricted single-face bound. -/
def FaceRound (l : ℕ+) (τ r ρ : ℝ) (k : ℤ) (m n : ℕ) (γ B : ℝ) :=
  ∀ {N M : Shape} {W : Laws N} {X Y : Laws M},
  ForwardHistory l τ r ρ k n B W X Y → Tall m M →
  Saved W Y (lost M γ B) ∧ (Tall (2*m) M → Faces W X r (γ*B))

def TwoSamples (l : ℕ+) (τ r ρ : ℝ) (k : ℤ) (m n : ℕ) (B C c t H K : ℝ) :=
  ∃ a b : Reference l τ r ρ k n B C c t m, Witnesses a b H K

def LossStep (l : ℕ+) (τ ρ γ B : ℝ) :=
  ∀ M : Shape,
    exp (-lost (fine l M) γ (l.val*B)) +
      (3*count (fine l M)*exp (-(γ*(l.val*B))) + noiseCost M (B/τ) ρ)
      ≤ exp (-lost M γ B)

/-- No simultaneous use of the tail being proved. Survival is shown
first on every box using only the preceding, finer grid. -/
theorem round_at (hl : 2 ≤ l.val) (hr : 0 ≤ r)
    (p : Prices c D) (q : 0 ≤ t) (j : 0 ≤ C)
    (data : TwoSamples l τ r ρ k m n B C c t H K)
    (o : RoundBudget H C D K t r γ B) (d₀ : LossStep l τ ρ γ B)
    (old : ∀ i, i+1=n → FaceRound l τ r ρ k m i γ (l.val*B)) :
    FaceRound l τ r ρ k m n γ B := by
  have survive : ∀ {N M : Shape} {W : Laws N} {X Y : Laws M},
      ForwardHistory l τ r ρ k n B W X Y → Tall m M → Saved W Y (lost M γ B) := by
    intro N M W X Y hist u
    cases hist with
    | bare =>
      constructor <;> rw [sub_self,zero_div] <;> exact (exp_pos _).le
    | next prev Q h eq pass =>
      obtain ⟨x,y⟩ := old _ rfl prev (fun i => (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans
        (tall_prev hl u i))
      exact save_next prev x hr (y (tall_prev hl u)) Q h eq pass (d₀ _)
  obtain ⟨a,b,checks⟩ := data
  intro N M W X Y v f
  exact ⟨survive v f,checks.transfer (survive a.history a.size) (survive b.history b.size)
    p q j o v.unrestricted⟩

/-- One beta threshold, then all lengths of history. -/
theorem all_rounds (hl : 32 ≤ l.val) (hr : 0 ≤ r)
    (p : Prices c D) (q : 0 ≤ t) (j : 0 ≤ C) (ht : 0 < τ) (hh : 1 ≤ H)
    (a : 0 < γ) (u : 32*γ ≤ t*r) (e : 32*γ ≤ ρ/(2*τ))
    (data : ∀ᶠ B : ℝ in atTop, ∀ n, TwoSamples l τ r ρ k m n B C c t H K) :
    ∀ᶠ B : ℝ in atTop, ∀ n, FaceRound l τ r ρ k m n γ B := by
  have h₁ : 32 ≤ (l.val:ℝ) := by exact_mod_cast hl
  have x := loss_step h₁ ht a e
  have y := round_eventually H C D K hh a u
  obtain ⟨B₀,w⟩ := eventually_atTop.1 (data.and (x.and y))
  have z : ∀ n : ℕ, ∀ B ≥ B₀, FaceRound l τ r ρ k m n γ B := by
    intro n
    induction n with
    | zero =>
      intro B b
      obtain ⟨v,s,g⟩ := w B b
      exact round_at (by omega) hr p q j (v 0) g s (fun i h => by omega)
    | succ n ih =>
      intro B b
      obtain ⟨v,s,g⟩ := w B b
      refine round_at (by omega) hr p q j (v _) g s ?_
      intro i hi
      have h : i = n := by omega
      subst i
      exact @ih _ (b.trans (le_mul_of_one_le_left (zero_le_one.trans g.scale)
        (by linarith only [h₁])))
  filter_upwards [eventually_ge_atTop B₀] with B h n
  exact @z n B h

end
end YMCS.Torus.Vacuum.Forest

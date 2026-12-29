import CloverShellInteriorMirror
/-! Reprice a single test at a different radius while retaining the fixed comparison tori. -/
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

variable {m : ℕ} {δ η : ℝ}
local notation "Ref" => Reference l τ r ρ k n B C c t m

theorem Reference.at_radius {a : Ref} (s : Saved a.W a.Y (lost a.last γ B))
    (p : Prices c D) (q : 0 ≤ t) (j : 0 ≤ C) (b : RoundBudget H C D K t δ γ B)
    (h : count a.last ≤ H) :
    Faces a.W a.X δ (16*γ*B) := by
  obtain ⟨g,w,_⟩ := a.history.original
  have v := a.history.process
  have y := (v.pairs g).1
  have tm := a.links.moments p b.scale v g w
  have o : exp (-lost a.last γ B) +
      exp (-(t*B*δ - treePrice a.last B C 0 D)) ≤ exp (-(16*γ*B)) := by
    rw [exp_lost,neg_sub,treePrice]
    refine le_trans ?_ b.tail
    have k : 0 ≤ slope C 0 D := by
      have _ := p.price
      unfold slope
      positivity
    exact add_le_add (mul_le_mul_of_nonneg_right h (exp_pos _).le)
      (exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left h k]))
  intro e
  exact uncut v g w s (tm.away w y (mul_nonneg q (zero_le_one.trans b.scale))
    (bad_away δ e)) o

theorem Reference.at_pressure {a : Ref} (s : Saved a.W a.Y (lost a.last γ B))
    (p : Prices c D) (q : 0 ≤ t) (b : RoundBudget H C D K t δ γ B)
    (h : count a.last ≤ H) :
    CenterRange a.last B C D a.W.zE (a.Y.e 1) ∧
    CenterRange a.last B C D a.W.zP (a.Y.p 1) := by
  obtain ⟨g,w,_⟩ := a.history.original
  apply a.links.calibrate p b.scale q a.history.process g w s
  rw [exp_lost]
  exact (mul_le_mul_of_nonneg_right h (exp_pos _).le).trans b.survival

theorem Witnesses.new_radius {a b : Ref} (d₀ : Witnesses a b H K)
    (s₀ : Saved a.W a.Y (lost a.last γ B)) (s₁ : Saved b.W b.Y (lost b.last γ B))
    (p : Prices c D) (q : 0 ≤ t) (j : 0 ≤ C) (u : RoundBudget H C D K t δ γ B)
    (mirror : MirrorAt δ a b W X) :
    Faces W X δ (γ*B) := by
  have l₀ := d₀.bound
  have l₁ : count b.last ≤ H := by linarith only [count_pos b.last,l₀,d₀.ratio]
  have h := a.at_pressure s₀ p q u l₀
  have h₁ := b.at_pressure s₁ p q u l₁
  have x := zero_lt_one.trans_le u.scale
  have m₀ := heat_comparison h.1 h₁.1 j p.price x d₀.ratio l₀ d₀.empty
  have m₁ := heat_comparison h.2 h₁.2 j p.price x d₀.ratio l₀ d₀.pair
  intro i
  obtain ⟨f,y,z⟩ := mirror i
  have good := a.at_radius s₀ p q j u l₀ f
  exact ⟨y.rare m₀ u good.1,z.rare m₁ u good.2⟩

end
end YMCS.Torus.Vacuum.Forest

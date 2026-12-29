import UncutReference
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
local notation "Ref" => Reference l τ r ρ k n B C c t m

/-- Reflection of the *unrestricted* single face test in a cell.
The witnessing face of the cube may depend on the target face. -/
def Reflected (a b : Ref) (W : Laws N) (X : Laws M) :=
  ∀ e : Site M × Axis, ∃ f : Site a.last × Axis,
    Spread b.W.zE a.W.zE ((badFace r e).pure X / W.zE)
      ((badFace r f).pure a.X / a.W.zE) ∧
    Spread b.W.zP a.W.zP ((badFace r e).doubled X / W.zP)
      ((badFace r f).doubled a.X / a.W.zP)

/-- The only comparisons of different histories used at this depth.
The center conditions compare the *unintegrated last densities*. -/
structure Witnesses (a b : Ref) (H K : ℝ) : Prop where
  ratio : count a.last = 2*count b.last
  bound : count a.last ≤ H
  empty : 2*log (b.Y.e 1) - log (a.Y.e 1) ≤ K
  pair : 2*log (b.Y.p 1) - log (a.Y.p 1) ≤ K
  spread : ∀ {N M : Shape} {W : Laws N} {X : Laws M},
    ForwardHistory l τ r ρ k n B W X X → Tall (2*m) M → Reflected a b W X

theorem Witnesses.transfer {a b : Ref} (d₀ : Witnesses a b H K)
    (s₀ : Saved a.W a.Y (lost a.last γ B)) (s₁ : Saved b.W b.Y (lost b.last γ B))
    (p : Prices c D) (q : 0 ≤ t) (j : 0 ≤ C) (u : RoundBudget H C D K t r γ B)
    (v : ForwardHistory l τ r ρ k n B W X X) (e : Tall (2*m) M) :
    Faces W X r (γ*B) := by
  have l₀ := d₀.bound
  have l₁ : count b.last ≤ H := by linarith only [count_pos b.last,l₀,d₀.ratio]
  have h := a.pressures s₀ p q u l₀
  have h₁ := b.pressures s₁ p q u l₁
  have x := zero_lt_one.trans_le u.scale
  have m₀ := heat_comparison h.1 h₁.1 j p.price x d₀.ratio l₀ d₀.empty
  have m₁ := heat_comparison h.2 h₁.2 j p.price x d₀.ratio l₀ d₀.pair
  intro i
  obtain ⟨f,y,z⟩ := d₀.spread v e i
  have good := a.strong s₀ p q j u l₀ f
  exact ⟨y.rare m₀ u good.1,z.rare m₁ u good.2⟩

end
end YMCS.Torus.Vacuum.Forest

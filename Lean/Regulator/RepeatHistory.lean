import RepeatRoot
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

variable {a : Double M N} {μ : ℝ}

theorem Steps.both (v : Steps l C μ ε k m n a X W) (h : Tall m M)
    (e₁ : 4 ≤ m) (hε : Squares.linkPrice * ε ≤ width)
    (p : bill k ≤ C) (q : μ ≤ decayRate) :
    Both l C μ ε m a X W := by
  induction v with
  | bare m a β => exact start a l k β h e₁ hε p q
  | @next m n M N a s I J prev P Q hs f g ih =>
    have e : 4 ≤ l.val*m := e₁.trans (Nat.le_mul_of_pos_left m l.property)
    obtain ⟨i,j⟩ := ih (finer_height h l) e
    rw [Nat.cast_mul] at i j
    exact ⟨.step i f,.step j g⟩

theorem Steps.centers (v : Steps l C μ ε k m n a X W) (hl : 2 ≤ l.val)
    (h : Tall m M) (e₁ : 4 ≤ m) (r : 0 ≤ ε) (hε : Squares.linkPrice * ε ≤ width)
    (p : bill k ≤ C) (u : 0 < μ) (q : μ ≤ decayRate) :
    2*log (X.e 1) - log (W.e 1) ≤ 4*coverReserve C μ 4 * count M ∧
    2*log (X.p 1) - log (W.p 1) ≤ 4*coverReserve C μ 4 * count M := by
  obtain ⟨x,y⟩ := v.both h e₁ hε p q
  have nn := (bill_nn _).trans p
  have a₁ : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  exact ⟨x.center hl nn u a₁ le_rfl (center a r),y.center hl nn u a₁ le_rfl (center a r)⟩

end Repeated

end
end YMCS.Torus.Vacuum.Forest

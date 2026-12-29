import StripBare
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

namespace Coupling
variable {x : Site M} {y : Site N} {U : Field M} {V : Field N} {g : Test N}

variable {m : ℕ} {a b : Reference l τ r ρ k n B C c t m}

/-- The only remaining reflection statement is a sewing and
transfer statement at the original Wilson cutoff. -/
theorem strip_use (hl : 2 ≤ l.val) (p : 58 ≤ m)
    (d : Full m a.last) (j : Half m b.last)
    (data : Disperse k (B*(l.val:ℝ)^n) (l.val^n*m))
    (h : ForwardHistory l τ r ρ k n B W X Y)
    (w : Tall (2*m) M) : Reflected a b W X := by
  rintro ⟨x,i⟩
  have l₁ : Tall (2*27) M := fun i => le_trans (by omega) (w i)
  have l₂ : Tall (2*27) a.last := fun i => le_trans (by omega) (d i).symm.le
  obtain ⟨u,v,g,g',q,e,e',_,_⟩ := pull hl h a.history l₁ l₂ (by decide : 1+26 ≤ 27)
    (twin_face x 0 r i)
  have t₀ := data N a.initial b.initial (tall_start h w) (full_start a.history d)
    (half_start b.history j) (cell_margin l n p) q
  refine ⟨(0,i),?_⟩
  rw [e.1,e'.1,e.2.1,e'.2.1,original_law h,original_law a.history,original_law b.history]
  exact ⟨StripPrice.Transfer.bound t₀.1,StripPrice.Transfer.bound t₀.2⟩

end Coupling

end
end YMCS.Torus.Vacuum.Forest

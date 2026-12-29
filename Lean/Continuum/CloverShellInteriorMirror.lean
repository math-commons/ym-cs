import CloverShellInteriorGoal
/-! The event threshold in the reflected test is independent of the history cuts. -/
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

def MirrorAt (δ : ℝ) (a b : Ref) (W : Laws N) (X : Laws M) :=
  ∀ e : Site M × Axis, ∃ f : Site a.last × Axis,
    Spread b.W.zE a.W.zE ((badFace δ e).pure X / W.zE)
      ((badFace δ f).pure a.X / a.W.zE) ∧
    Spread b.W.zP a.W.zP ((badFace δ e).doubled X / W.zP)
      ((badFace δ f).doubled a.X / a.W.zP)

namespace Coupling
variable {x : Site M} {y : Site N} {U : Field M} {V : Field N} {g : Test N}

variable {m : ℕ} {a b : Reference l τ r ρ k n B C c t m}

/-- The scalar inequality survives taking the original Haar integral.
The empty model is exactly the zero-copy case. -/
theorem mirror_face (δ : ℝ) (hl : 2 ≤ l.val) (p : 58 ≤ m)
    (d : Full m a.last) (j : Half m b.last)
    (base : 0 ≤ B)
    (data : ∀ j ∈ ({0,k} : Finset ℤ), FiniteWilson j (B*(l.val:ℝ)^n) (l.val^n*m))
    (h : ForwardHistory l τ r ρ k n B W X Y)
    (w : Tall (2*m) M) : MirrorAt δ a b W X := by
  rintro ⟨x,i⟩
  have l₁ : Tall (2*27) M := fun i => le_trans (by omega) (w i)
  have l₂ : Tall (2*27) a.last := fun i => le_trans (by omega) (d i).symm.le
  obtain ⟨u,v,g,g',q,e,e',_,_⟩ := pull hl h a.history l₁ l₂ (by decide : 1+26 ≤ 27)
    (twin_face x 0 δ i)
  have t₀ (j' : ℤ) (e₀ : j' ∈ ({0,k} : Finset ℤ)) :=
    data j' e₀ N a.initial b.initial (tall_start h w) (full_start a.history d)
    (half_start b.history j) (cell_margin l n p) q
  refine ⟨(0,i),?_⟩
  rw [e.1,e'.1,e.2.1,e'.2.1,original_law h,original_law a.history,original_law b.history]
  have r₀ : 0 ≤ B*(l.val:ℝ)^n := by positivity
  have e₀ := (t₀ 0 (by simp)).spread r₀
  have replace (M : Shape) := (empty_law (B*(l.val:ℝ)^n) k (Test.sure M)).2
  rw [replace b.initial,replace a.initial,replace N,
      (empty_law _ k g).1,(empty_law _ k g').1] at e₀
  exact ⟨e₀,(t₀ k (by simp)).spread r₀⟩

end Coupling

end
end YMCS.Torus.Vacuum.Forest


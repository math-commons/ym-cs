import UncutInduction
import PositiveComparison
import StripDissemination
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

variable {μ L : ℝ} {m : ℕ}
local notation "Ref" => Reference l τ r ρ k n B C c t m

def Tested (h x p q : ℝ) := YMCS.StripPrice.Transfer (2*log h-log x) p q

/-- Tested with respect to the two ORIGINAL traces for each shape.
Each comparison of centers uses the two RETAINED densities. -/
structure PositiveInputs (a b : Ref) (H D μ L : ℝ) : Prop where
  ratio : count a.last = 2*count b.last
  bound : count a.last ≤ H
  empty : ∃ R, FoldHistory l 2 D μ L b.Y.e a.Y.e R ∧ R 1 1
  pair : ∃ R, FoldHistory l 2 D μ L b.Y.p a.Y.p R ∧ R 1 1
  strips : ∀ {N M : Shape} {W : Laws N} {X : Laws M},
    ForwardHistory l τ r ρ k n B W X X → Tall (2*m) M →
    ∀ e : Site M × Axis, ∃ f : Site a.last × Axis,
      Tested b.W.zE a.W.zE ((badFace r e).pure X / W.zE)
        ((badFace r f).pure a.X / a.W.zE) ∧
      Tested b.W.zP a.W.zP ((badFace r e).doubled X / W.zP)
        ((badFace r f).doubled a.X / a.W.zP)

theorem PositiveInputs.samples {a b : Ref} (i : PositiveInputs a b H D μ L)
    (hl : 2 ≤ l.val) (hd : 0 ≤ D) (hu : 0 < μ) (hr : 1 ≤ L) :
    TwoSamples l τ r ρ k m n B C c t H (4*coverReserve D μ 4 * H) := by
  have o : count b.last ≤ H := by linarith only [i.ratio,i.bound,count_pos b.last]
  obtain ⟨_,g,u⟩ := i.empty
  obtain ⟨_,h,v⟩ := i.pair
  refine ⟨a,b,i.ratio,i.bound,g.center hl hd hu hr o u,h.center hl hd hu hr o v,?_⟩
  intro N M W X j height e
  obtain ⟨f,x,y⟩ := i.strips j height e
  exact ⟨f,YMCS.StripPrice.Transfer.bound x,YMCS.StripPrice.Transfer.bound y⟩

end
end YMCS.Torus.Vacuum.Forest

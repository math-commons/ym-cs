import CellUse
import CellWilson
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


lemma ForwardHistory.lower (h : ForwardHistory l τ r r k n B W X Y) (q : u ≤ r) :
    ForwardHistory l τ u u k n B W X Y := by
  induction h with
  | bare => exact .bare _ _
  | next _ Q p eq pass ih =>
    exact .next ih Q p eq (fun U V f a =>
      pass U V (fun x i j => (f x i j).trans q) (fun i => (a i).trans q))

def Reference.lower (a : Reference l τ r r k n B C c t m) (q : u ≤ r) :
    Reference l τ u u k n B C c t m :=
  ⟨_,_,a.W,a.X,a.Y,a.history.lower q,a.size,a.links⟩

theorem lowered (hl : 2 ≤ l.val) (hm : 58 ≤ m) (p : 0 ≤ B)
    (a b : Reference l τ r r k n B C c t m)
    (d : Coupling.Full m a.last) (e : Coupling.Half m b.last)
    (s₀ : count a.last = 2*count b.last) (size : count a.last ≤ H)
    (h : 2*log (b.Y.e 1) - log (a.Y.e 1) ≤ K)
    (g : 2*log (b.Y.p 1) - log (a.Y.p 1) ≤ K)
    (q : u ≤ r) : TwoSamples l τ u u k m n B C c t H K := by
  refine ⟨a.lower q,b.lower q,s₀,size,h,g,?_⟩
  intro N M W X v w
  exact Coupling.finite_use hl hm d e p
    (fun _ _ => Bridge.Chart.finite_wilson (by positivity) _ _) v w

end
end YMCS.Torus.Vacuum.Forest

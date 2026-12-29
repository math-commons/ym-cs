import CellEvents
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


/-- The actual uncut forward densities on a prescribed terminal grid.
At depth n the initial periods and coupling are multiplied by l^n. -/
def canonical (l : ℕ+) (ht : 0 < τ) (k : ℤ) :
    (n : ℕ) → (M : Shape) → (B : ℝ) → 0 ≤ B → Laws M
  | 0,M,B,_ => Laws.start M B k
  | n+1,M,B,p =>
    (canonical l ht k n (fine l M) (l.val*B) (by positivity)).out
      (Cut.whole l M) (show 0 ≤ B/τ by positivity)

lemma runs (l : ℕ+) (ht : 0 < τ) (k : ℤ) (n : ℕ) (M : Shape) (p : 0 ≤ B) :
    ∃ (N : Shape) (W : Laws N),
      ForwardHistory l τ 0 0 k n B W (canonical l ht k n M B p) (canonical l ht k n M B p) := by
  induction n generalizing M B with
  | zero => exact ⟨_,_,.bare M B⟩
  | succ n ih =>
    obtain ⟨N,W,h⟩ := ih (fine l M) (show 0 ≤ l.val*B by positivity)
    exact ⟨_,_,.next h (Cut.whole l M) (by positivity) rfl (fun _ _ _ _ => rfl)⟩

lemma canonical_totals (h : ForwardHistory l τ 0 0 k n B W X X) :
    X.good ∧ X.positive ∧ X.zE = W.zE ∧ X.zP = W.zP := by
  obtain ⟨g,e,_⟩ := h.original
  have a : X.zE = W.zE := h.process.totals.2.1
  have b : X.zP = W.zP := h.process.totals.2.2
  exact ⟨(h.process.pairs g).1,⟨a.symm ▸ e.1,b.symm ▸ e.2⟩,a,b⟩

lemma normalized (h : ForwardHistory l τ 0 0 k n B W X X) (t : Faces W X s A) :
    Faces X X s A := by
  intro e
  obtain ⟨_,_,a,b⟩ := canonical_totals h
  rw [Test.rare,a,b]
  exact t e

end
end YMCS.Torus.Vacuum.Forest

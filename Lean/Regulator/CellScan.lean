import CellScaleTest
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

def chancesOf (X : Laws M) (f : Test M) : ℝ × ℝ :=
  (f.pure X / X.zE, f.doubled X / X.zP)

lemma back_chances (f : Test M) (I : Laws (fine l M)) (p : 0 ≤ s) :
    chancesOf I (Test.back (Cut.whole l M) p f) =
    chancesOf (I.out (Cut.whole l M) p) f := by
  have r := (Run.start (W := I)).step (Cut.whole l M) p
  have a : (I.out (Cut.whole l M) p).zE = I.zE := r.totals.2.1
  have b : (I.out (Cut.whole l M) p).zP = I.zP := r.totals.2.2
  rw [chancesOf,chancesOf,a,b,Test.empty,Test.pair]

/-- The probability of exceeding a scale-dependent cap on any grid.
On the current grid the test is one outside the cap. Inside the cap it
is the conditional probability of a later hit. The final continuation
is zero for a scan through the terminal grid. -/
def scan (l : ℕ+) (ht : 0 < τ) (k : ℤ) (A α δ : ℝ) :
    (n : ℕ) → (M : Shape) → (B : ℝ) → 0 ≤ B → Test M → ℝ × ℝ
  | 0,M,B,_,f => chancesOf (Laws.start M B k) (alert (allowance A α δ B) f)
  | n+1,M,B,h,f =>
    scan l ht k A α δ n (fine l M) (l.val*B) (by positivity)
      (Test.back (Cut.whole l M) (show 0 ≤ B/τ by positivity) (alert (allowance A α δ B) f))

def noneLeft (M : Shape) : Test M :=
  ⟨fun _ => 0,measurable_const,fun _ => le_rfl,fun _ => zero_le_one⟩
end
end YMCS.Torus.Vacuum.Forest

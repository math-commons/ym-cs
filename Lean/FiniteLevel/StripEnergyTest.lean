import StripMatch
/-!
# A single strip test realizes the same two energy layers at every ambient length
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.FiniteLevel.Flow.Strips
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart (dim height)
open LengthChange
variable {N : Shape} {a b j r s l n m t : ℕ} {β : ℝ} {k : ℤ}
variable {I J S R : Type} [Fintype I] [Fintype J] [Fintype S] [Fintype R]
variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}
open FiveBox FiveBox.SiteCut FiveBox.LocalDet Torus.Vacuum.Forest
open Physical
variable {C D c δ : ℝ}

def test (d : EvenBox (rect a b r r)) (β : ℝ) (l j : ℕ) (X : Port a b r) : ℂ :=
  ↑(Seam.pair (seam d) β l j (LinkRP.fill X))

lemma test_cont (d : EvenBox (rect a b r r)) (β : ℝ) (l j : ℕ) :
    Continuous (test d β l j) :=
  Complex.continuous_ofReal.comp
    ((Seam.pair (seam d) β l j).continuous.comp LinkRP.fill_cont)

lemma test_front (d : EvenBox (rect a b r r)) (g : EvenBox (rect a b r s))
    (h : 1 ≤ j) (e : j+2 < r) (β : ℝ) (l : ℕ) (U : Torus.Field (rect a b r s)) :
    test d β l j (front (N:=rect a b r s) (LengthChange.count a b r s) U) =
      ↑(Seam.pair (seam g) β l j U) +
        ↑(2*(intensiveMean (rect a b r s) l β - intensiveMean (rect a b r r) l β)) := by
  change (Seam.pair (seam d) β l j (shortField U):ℂ) = _
  rw [pair_eq,pair_eq,← Nat.cast_add_one,← Nat.cast_add_one,
    cross_row h (by omega),cross_row (j:=j+1) (by omega) (by omega)]
  push_cast
  ring

lemma test_early (d : EvenBox (rect a b r r)) (h : 1 ≤ j) (e : j+2 < r)
    (β : ℝ) (l : ℕ) (U : Torus.Field (rect a b r r)) :
    test d β l j (early (N:=rect a b r r) (LengthChange.count a b r r) U) =
      ↑(Seam.pair (seam d) β l j U) := by
  simpa only [sub_self,mul_zero,Complex.ofReal_zero,add_zero] using! test_front d d h e β l U

lemma test_square (d : EvenBox (rect a b r r)) (h : 1 ≤ j) (e : j+2 < r)
    (β : ℝ) (l : ℕ) :
    LengthChange.square (LengthChange.count a b r r) β l (test d β l j) =
      Seam.lag (seam d) β l j := by
  rw [Padding.square_identify _ _ _ _ _ (test_early d h e β l)]
  exact identify d j β l

theorem select (u : Halving.ready (rect a b r r) β) (p : Prices 1 D) (l : ℕ)
    (q : 0 < δ) (v : Seam.variance (rect a b r r) β l ≤ δ/8)
    (y : 4*(δ+720*Real.exp (Mirror.fee l D)^2) < (r+1:ℝ)*(δ/2)) :
    ∃ j : ℕ, 1 ≤ j ∧ j+2 < r ∧
      LengthChange.square (LengthChange.count a b r r) β l (test u.1 β l j) ≤ δ := by
  have t := Seam.choose_date (seam u.1) β l q (by positivity :
    0 ≤ 720*Real.exp (Mirror.fee l D)^2) v
    (fun t => (abs_le.mp (Seam.lag_bound _ t u.1 p u.2.1 (Mirror.fund p l u.2.2))).1)
    (by rw [half,Nat.cast_add,Nat.cast_one]; exact y)
  obtain ⟨j,h,g,w⟩ := t
  rw [half] at g
  exact ⟨j,h,by omega,(test_square u.1 h (by omega) β l).trans_le w⟩

#print axioms test_cont
#print axioms test_front
#print axioms test_square
#print axioms select

end YMCS.Marked.FiniteLevel.Flow.Strips

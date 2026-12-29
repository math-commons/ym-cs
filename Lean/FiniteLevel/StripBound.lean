import StripHistory
/-!
# One small reflected square controls every complementary history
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

variable {L : History (rect a b r s)}

def offset (a b r s l : ℕ) (β : ℝ) :=
  2 * (intensiveMean (rect a b r s) l β - intensiveMean (rect a b r r) l β)

def reading (d : EvenBox N) (β : ℝ) (l j : ℕ) (L : History N) :=
  Seam.probe β l (Seam.witness L) (Seam.pair (seam d) β l j)

lemma cross_read (d : EvenBox (rect a b r r)) (g : EvenBox (rect a b r s))
    (h : 1 ≤ j) (e : j+2 < r) (β : ℝ) (l : ℕ) (f : Port a b s → ℂ)
    (z : ∀ U, conj (f (back (N:=rect a b r s) (LengthChange.count a b r s) U)) = Layer.eval L U) :
    joinMean (LengthChange.count a b r s) β l (test d β l j) f =
      reading g β l j L + offset a b r s l β • expectation β l (Layer.eval L) := by
  rw [reading,← show Seam.probe β l (Seam.witness L) 1 = expectation β l (Layer.eval L)
    from Seam.unit _ _,← map_smul,← map_add,Seam.probe_apply,joinMean]
  apply congrArg (expectation _ _)
  funext U
  rw [z,test_front d g h e]
  simp only [Seam.witness,ContinuousMap.coe_mk,ContinuousMap.add_apply,ContinuousMap.smul_apply,
    ContinuousMap.one_apply,smul_eq_mul,one_mul,Complex.ofReal_add,offset,mul_comm]

theorem history_bound (d : EvenBox (rect a b r r)) (g : EvenBox (rect a b r s))
    (u : EvenBox (rect a b s s)) (h : 1 ≤ j) (e : j+2 < r) (v : 0 ≤ β) (l : ℕ)
    (p : behind r L) :
    ‖reading g β l j L‖ ≤
      Real.sqrt (LengthChange.square (LengthChange.count a b r r) β l (test d β l j) *
        weight β l a b r s) + |offset a b r s l β| := by
  obtain ⟨f,c,z,y⟩ := back_test u β l p
  have x := test_cont d β l j
  have w := schwarz v l x c
  rw [cross_read d g h e β l f z] at w
  have i := w.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right
    (square_nn v l x) y) (weight_pos v ..).le)
  have t := Real.le_sqrt_of_sq_le i
  have a := _root_.norm_smul (offset a b r s l β) (expectation β l (Layer.eval L))
  rw [Real.norm_eq_abs] at a
  have o := a.trans_le (mul_le_of_le_one_right (abs_nonneg _) (Layer.expectation_bound g β l L))
  have sub (x y : ℂ) : ‖x‖ ≤ ‖x+y‖ + ‖y‖ := by simpa using norm_sub_le (x+y) y
  exact (sub _ _).trans (add_le_add t o)

#print axioms cross_read
#print axioms history_bound

end YMCS.Marked.FiniteLevel.Flow.Strips

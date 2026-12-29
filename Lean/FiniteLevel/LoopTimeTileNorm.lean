import LoopTimeTileWall
/-!
# Real one-plane means and the absolute signed rectangle estimate
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

open scoped NNReal InnerProductSpace
open Grid (Data)
open History
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : History → E}

namespace Tile
open Bar (trace bound cycle peel)
variable {i j k : Axis} {c : Cut N} {m n l s : ℕ} {β : ℝ}

lemma unit_mean (d : EvenBox N) (b : 1 ≤ β) (l : ℕ) :
    expectation β l (fun _ : Field N => 1) = 1 := by
  obtain ⟨_,e⟩ := even_time d
  have z : Z N β l ≠ 0 := by
    rw [total_real e,Ne,Complex.ofReal_eq_zero]
    exact (total_pos e l β d b).ne'
  simpa only [expectation,mul_one] using
    (show (∫ U, density β l U ∂prior N) / Z N β l = 1 from div_self z)

lemma mono (d : EvenBox N) (b : 1 ≤ β) (l : ℕ) {x : Site N} {k : Axis}
    {f g : Field N → ℂ} (p : On k x f) (q : On k x g) (h : Continuous f)
    (u : Continuous g) (t : ∀ U, f U ≤ g U) :
    expectation β l f ≤ expectation β l g := by
  rw [← sub_nonneg,minus_mean _ _ u h]
  exact positive d b _ (k:=k) (x:=x)
    (fun U V a => congrArg₂ (·-·) (q U V a) (p U V a)) (u.sub h)
    (fun U => sub_nonneg.mpr (t U))

lemma deficit (d : EvenBox N) (b : 1 ≤ β) (l : ℕ)
    {X : Contour N} {x : Site N} {k : Axis} (p : On k x X.value) :
    ‖expectation β l X.value - 1‖ = 1 - (expectation β l X.value).re := by
  have h : expectation β l X.value ≤ 1 := by
    conv_rhs => rw [← unit_mean d b l]
    refine mono d b l p (fun _ _ _ => rfl) X.continuous continuous_const (fun U => ?_)
    have t : ((X.value U).re:ℂ) = X.value U := Complex.conj_eq_iff_re.mp (X.real U)
    rw [← t,← sub_nonneg,Complex.nonneg_iff]
    exact ⟨sub_nonneg.mpr ((Complex.re_le_norm (X.value U)).trans (X.bound _)),by simp⟩
  rw [norm_sub_rev]
  have z := Complex.nonneg_iff.mp (sub_nonneg.mpr h)
  have q : ((1 - expectation β l X.value).re:ℂ) = 1 - expectation β l X.value :=
    Complex.ext rfl z.2
  exact (congrArg Norm.norm q.symm).trans (Complex.norm_of_nonneg z.1)


open Vacuum.Forest
variable {D cost : ℝ} (d : EvenBox N) (b : 4 ≤ β) (g : Prices 1 D)
    (w : Mirror.Funded N β l D cost) (y : i ≠ j) (x : Site N)


include d b g w y in
theorem norm_area (n s : ℕ) (q : n ≤ (N i).val) (h : s ≤ (N j).val) :
    ‖expectation β l (rectangle x i j n s).value - 1‖ ≤
      32 * Real.exp cost * ((n:ℝ)*s / β) := by
  obtain ⟨k,a,t⟩ := (by decide : ∀ i j : Axis, ∃ k, i ≠ k ∧ j ≠ k) i j
  rw [deficit d (by linarith : 1 ≤ β) l (rectangle_on a t x n s)]
  exact (area d b g w y x n s q h).trans_eq (by ring)

end Tile

#print axioms Tile.unit_mean
#print axioms Tile.mono
#print axioms Tile.deficit
#print axioms Tile.norm_area

end YMCS.Torus.WilsonLoop.Time

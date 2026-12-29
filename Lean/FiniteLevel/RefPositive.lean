import RefFloor
import LoopTimeTileNorm
/-!
# Strict positivity of the original complex rectangle integral after normalization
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

namespace Reference
open Vacuum.Forest
variable {i j : Axis} {m n l s : ℕ} {β : ℝ}


lemma rectangle_real (d : EvenBox N) (β : ℝ) (b : 1 ≤ β) (l : ℕ)
    (x : Site N) (i j : Axis) (n m : ℕ) :
    expectation β l (rectangle x i j n m).value = (R N β l i j n m : ℂ) := by
  obtain ⟨k,y,z⟩ := (by decide : ∀ i j : Axis, ∃ k, i ≠ k ∧ j ≠ k) i j
  let X := rectangle x i j n m
  have h : expectation β l X.value ≤ 1 := by
    conv_rhs => rw [← Tile.unit_mean d b l]
    refine Tile.mono d b l (Tile.rectangle_on y z x n m) (fun _ _ _ => rfl)
      X.continuous continuous_const (fun U => ?_)
    have t : ((X.value U).re:ℂ) = X.value U := Complex.conj_eq_iff_re.mp (X.real U)
    rw [← t,← sub_nonneg,Complex.nonneg_iff]
    exact ⟨sub_nonneg.mpr ((Complex.re_le_norm (X.value U)).trans (X.bound _)),by simp⟩
  have u := (Complex.nonneg_iff.mp (sub_nonneg.mpr h)).2
  exact Complex.ext (Tile.start β l i j m x n) (by simpa [Complex.sub_im,X] using u)

theorem positive (l : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {N : Shape} {β : ℝ}, EvenBox N → 4 ≤ β → Real.log β ≤ LocalDet.BulkFree.volume N →
    C < β → ∀ {i j : Axis}, i ≠ j → ∀ {n m : ℕ}, 2*n ≤ (N i).val → 2*m ≤ (N j).val →
    0 < R N β l i j (2*n) (2*m) ∧
    (1-C/β)^(2*m*(2*n)) ≤ R N β l i j (2*n) (2*m) ∧
    ∀ x : Site N, 0 < expectation β l (rectangle x i j (2*n) (2*m)).value := by
  obtain ⟨D,a⟩ := prices (c:=1) zero_lt_one
  refine ⟨2*Real.exp (Mirror.fee l D),by positivity,?_⟩
  intro N β d b v w i j y n m h k
  obtain ⟨r,g⟩ := funded_floor d b y l a v w h k
  refine ⟨r.trans_le g,g,fun x => ?_⟩
  rw [rectangle_real d β (by linarith)]
  exact Complex.zero_lt_real.mpr (r.trans_le g)

#print axioms rectangle_real
#print axioms positive

end Reference
end YMCS.Torus.WilsonLoop.Time

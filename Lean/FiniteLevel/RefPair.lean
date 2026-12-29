import RefCarry
/-!
# Signed connected positivity for two measured copies across a site plane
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


variable (c : Cut N) (p : i ≠ c.axis) (q : j ≠ c.axis) (x : Site N)
    (u : c.height x ≤ c.width)
include p q

lemma opposite (m n : ℕ) (U : Field N) :
    conj ((rectangle x i j m n).value (c.mirror U)) =
      (rectangle (c.image x) i j m n).value U := by
  refine ((rectangle x i j m n).real (c.mirror U)).trans ?_
  rw [Contour.value,Contour.value,Tile.rect,Tile.rect,Tile.mirror_run c p,
    Tile.mirror_run c q,Tile.mirror_run c p,Tile.mirror_run c q,
    Tile.mirror_end c p,Tile.mirror_end c q]

include u

lemma one_side (m n : ℕ) : NearSide c (rectangle x i j m n).value := by
  intro B U V
  rw [Contour.value,Contour.value,Tile.rect,Tile.rect,Tile.near_base c p B U V x m u,
    Tile.near_base c q B U V _ n ((Tile.flat c p x m).trans_le u),
    Tile.near_base c p B U V _ m ((Tile.flat c q x n).trans_le u),
    Tile.near_base c q B U V x n u]

def joint (c : Cut N) (x : Site N) (i j : Axis) (m n : ℕ) (β : ℝ) (l : ℕ) :=
  expectation β l (fun U => (rectangle (c.image x) i j m n).value U *
    (rectangle x i j m n).value U)

theorem connected (d : EvenBox N) (b : 1 ≤ β) (m n l : ℕ) :
    (R N β l i j m n : ℂ)^2 ≤ joint c x i j m n β l := by
  let X := rectangle x i j m n
  let F : Fin 2 → Field N → ℂ := ![X.value, fun _ => 1]
  have t : ∀ a, Continuous (F a) :=
    Fin.forall_fin_two.mpr ⟨X.continuous,continuous_const⟩
  have v : ∀ a, NearSide c (F a) :=
    Fin.forall_fin_two.mpr ⟨one_side c p q x u m n,fun _ _ _ => rfl⟩
  let a := (R N β l i j m n : ℂ)
  have g := Bar.plain (l:=l) c d b F t v ![1,-a]
  simp only [Fin.sum_univ_two,F,X,Matrix.cons_val_zero,Matrix.cons_val_one,
    map_one,map_neg,show conj a = a from Complex.conj_ofReal _,mul_one,one_mul,
    opposite c p q x,Tile.unit_mean d b l,rectangle_real d β b] at g
  rw [← sub_nonneg]
  refine g.trans_eq ?_
  unfold joint a
  ring

theorem paired_ratio (d : EvenBox N) (b : 1 ≤ β) (m n l : ℕ)
    (r : 0 < R N β l i j m n) :
    1 ≤ joint c x i j m n β l / (expectation β l (rectangle x i j m n).value)^2 := by
  have h := connected c p q x u d b m n l
  rw [← Complex.ofReal_pow] at h
  have e := Complex.nonneg_iff.mp (sub_nonneg.mpr h)
  simp only [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero] at e
  have z : joint c x i j m n β l = ((joint c x i j m n β l).re:ℂ) :=
    Complex.ext rfl e.2.symm
  rw [rectangle_real d β b,← Complex.ofReal_pow,z,← Complex.ofReal_div,
    ← sub_nonneg,Complex.nonneg_iff,Complex.sub_re,Complex.sub_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.one_re,Complex.one_im,sub_zero]
  exact ⟨sub_nonneg.mpr ((one_le_div (by positivity)).mpr (sub_nonneg.mp e.1)),rfl⟩

#print axioms paired_ratio
#print axioms opposite
#print axioms one_side
#print axioms connected

end Reference
end YMCS.Torus.WilsonLoop.Time

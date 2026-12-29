import SeamPowers
/-!
# Half a period of link-reflected forms still gives the entire variance
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.Flow
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
open FiveBox FiveBox.CapSignal
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong.Eight
open Stencil
variable {N M : Shape} {β x y C δ : ℝ} {k : ℤ} {l n m r j : ℕ} {P : Period → ℝ}
open FiveBox.SiteCut FiveBox.LocalDet Torus.Vacuum.Forest
variable {D c : ℝ}
open Physical
namespace Seam
variable {Y : Probe N} {F G : Test N} {a r : ℝ}
variable {cut : SiteCut.Cut N}
variable {t : Date cut}

def lag (cut : SiteCut.Cut N) (β : ℝ) (k : ℤ) (t : Date cut) :=
  (probe β k 1 (pair cut β k t * mirror cut (pair cut β k (t+1)))).re

lemma lag_at (cut : SiteCut.Cut N) (β : ℝ) (k : ℤ) (t : Date cut) :
    lag cut β k t =
      (probe β k 1 (pair cut β k (t+t) * mirror cut (pair cut β k 1))).re := by
  rw [lag,translated cut t,map_mul,turn_pair]
  have a : turn cut t (mirror cut (pair cut β k (t+1))) =
      mirror cut (pair cut β k 1) := by
    simp only [pair,map_add,backward,show t+1-t=1 by abel,show t+1+1-t=1+1 by abel]
  rw [a]

lemma half_cover (cut : SiteCut.Cut N) (β : ℝ) (k : ℤ) :
    ∑ j ∈ range cut.width, pair cut β k ((j:Date cut)+j) =
      ((N cut.axis).val:ℝ) • total N β k := by
  have a := doubled cut.width (fun j => slice cut β k (j:Date cut))
  rw [← cut.period_width,← as_range (slice cut β k),all_slices] at a
  simpa only [Nat.cast_add,Nat.cast_one,pair] using a

lemma base_shift (cut : SiteCut.Cut N) (β : ℝ) (k : ℤ) (t : Date cut) :
    (probe β k 1 (total N β k * mirror cut (pair cut β k t))).re = 2 * variance N β k := by
  rw [shift_cross,base_cross]

theorem half_identity (cut : SiteCut.Cut N) (β : ℝ) (k : ℤ) :
    ∑ j ∈ range cut.width, lag cut β k j = 4*(cut.width:ℝ) * variance N β k := by
  simp only [lag_at]
  rw [← Complex.re_sum,← map_sum,← sum_mul,half_cover,smul_mul_assoc,map_smul,
    Complex.real_smul,Complex.re_ofReal_mul,base_shift,cut.period_width,Nat.cast_add]
  ring

lemma lag_bound (cut : SiteCut.Cut N) (t : Date cut)
    (d : EvenBox N) (p : Prices 1 D) (b : 4 ≤ β) (w : Mirror.Funded N β k D c) :
    |lag cut β k t| ≤ 720 * exp c ^ 2 := by
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [pair,pair,map_add,add_mul,mul_add,mul_add,map_add,map_add,map_add]
  have f := fun x y => slice_pair cut x y d p b w
  exact (norm_add_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add (f t (t+1)) (f t (t+1+1))))
    ((norm_add_le _ _).trans (add_le_add (f (t+1) (t+1)) (f (t+1) (t+1+1))))).trans_eq (by ring))

#print axioms lag_at
#print axioms half_cover
#print axioms half_identity
#print axioms lag_bound

end Seam

end YMCS.Marked.FiniteLevel.Flow

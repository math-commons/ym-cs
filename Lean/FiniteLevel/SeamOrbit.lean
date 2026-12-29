import SeamShift
import SeamParity
/-!
# The orbit of each reflected pair collapses to one base date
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

lemma turn_total (cut : SiteCut.Cut N) (s : Date cut) (β : ℝ) (k : ℤ) :
    turn cut s (total N β k) = total N β k := by
  have h : ∑ t, slice cut β k (t+s) = ∑ t, slice cut β k t :=
    Equiv.sum_comp (Equiv.addRight s) (slice cut β k)
  have a := congrArg (turn cut s) (all_slices cut β k)
  rw [map_sum,map_smul] at a
  simp only [forward,h,all_slices] at a
  exact (smul_right_injective _ (by positivity : ((N cut.axis).val:ℝ) ≠ 0) a).symm

lemma turn_pair (cut : SiteCut.Cut N) (s t : Date cut) (β : ℝ) (k : ℤ) :
    turn cut s (pair cut β k t) = pair cut β k (t+s) := by
  simp only [pair,map_add,forward,show t+1+s=t+s+1 by abel]

lemma turn_mirror (cut : SiteCut.Cut N) (t : Date cut) (β : ℝ) (k : ℤ) :
    turn cut t (mirror cut (pair cut β k t)) = mirror cut (pair cut β k 0) := by
  simp only [pair,map_add,backward,sub_self,show t+1-t=0+1 by abel]

lemma double_cover (cut : SiteCut.Cut N) (β : ℝ) (k : ℤ) :
    ∑ t, pair cut β k (t+t) = (2*(N cut.axis).val:ℝ) • total N β k := by
  unfold pair
  rw [both (slice cut β k),all_slices,two_mul,add_smul]

lemma shift_form (cut : SiteCut.Cut N) (t : Date cut) (β : ℝ) (k : ℤ) :
    probe β k 1 (pair cut β k t * mirror cut (pair cut β k t)) =
      probe β k 1 (pair cut β k (t+t) * mirror cut (pair cut β k 0)) := by
  rw [translated cut t,map_mul,turn_pair,turn_mirror]

lemma shift_cross (cut : SiteCut.Cut N) (t : Date cut) (β : ℝ) (k : ℤ) :
    probe β k 1 (total N β k * mirror cut (pair cut β k t)) =
      probe β k 1 (total N β k * mirror cut (pair cut β k 0)) := by
  rw [translated cut t,map_mul,turn_total,turn_mirror]

#print axioms turn_total
#print axioms double_cover
#print axioms shift_form
#print axioms shift_cross

end Seam

end YMCS.Marked.FiniteLevel.Flow

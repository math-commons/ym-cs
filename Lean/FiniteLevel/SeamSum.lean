import SeamLocal
/-!
# Summing the two-layer tests exactly recovers twice the centered total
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

def shift (cut : SiteCut.Cut N) (t : Date cut) : Site N := Pi.single cut.axis t

lemma shift_at (cut : SiteCut.Cut N) (t : Date cut) (x : Site N) :
    placeAt cut (t + (x cut.axis - cut.base)) x = x + shift cut t := by
  funext i
  by_cases h : i = cut.axis
  · subst i
    simp [placeAt,shift]
    abel
  simp [placeAt,shift,h]

lemma count (cut : SiteCut.Cut N) (f : Site N → ℝ) :
    ∑ t : Date cut, ∑ x, f (placeAt cut t x) = ((N cut.axis).val:ℝ) * ∑ x, f x := by
  have g (x : Site N) : ∑ t : Date cut, f (placeAt cut t x) =
      ∑ t : Date cut, f (x + shift cut t) := by
    rw [← Equiv.sum_comp (Equiv.addRight (x cut.axis-cut.base)) (fun t => f (placeAt cut t x))]
    simp only [Equiv.coe_addRight,shift_at]
  rw [sum_comm]
  simp_rw [g]
  rw [sum_comm]
  have a (t : Date cut) : ∑ x, f (x + shift cut t) = ∑ x, f x :=
    Equiv.sum_comp (Equiv.addRight (shift cut t)) f
  simp only [a,sum_const,card_univ,ZMod.card,nsmul_eq_mul]

def total (N : Shape) (β : ℝ) (k : ℤ) : Test N :=
  ⟨centeredEnergy k β,center_cont N k β⟩

lemma total_value (k : ℤ) (β : ℝ) (U : Torus.Field N) :
    total N β k U = β / V N * (Torus.energy U - energySum k N β) := rfl

lemma all_slices (cut : SiteCut.Cut N) (β : ℝ) (k : ℤ) :
    ∑ t, slice cut β k t = ((N cut.axis).val:ℝ) • total N β k := by
  ext U
  simp only [ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,slice_value,
    total_value,← mul_sum,sum_sub_distrib,strip_value,sum_const,card_univ,ZMod.card,
    nsmul_eq_mul]
  rw [count cut (fun x => ∑ i : Axis, SiteCut.mark true (x,i) U),← sum_mark,
    Fintype.sum_prod_type]
  ring

lemma all_pairs (cut : SiteCut.Cut N) (β : ℝ) (k : ℤ) :
    ∑ t, pair cut β k t = (2*(N cut.axis).val:ℝ) • total N β k := by
  simp only [pair,sum_add_distrib]
  have a : ∑ t, slice cut β k (t+1) = ∑ t, slice cut β k t :=
    Equiv.sum_comp (Equiv.addRight (1:Date cut)) (slice cut β k)
  rw [a,all_slices,two_mul,add_smul]

lemma fixed (cut : SiteCut.Cut N) (β : ℝ) (k : ℤ) :
    mirror cut (total N β k) = total N β k := by
  let d : Equiv.Perm (Place N) := ⟨_,_,cut.reflectMark_twice true,cut.reflectMark_twice true⟩
  ext U
  rw [mirror_apply,total_value,total_value,← sum_mark,← sum_mark]
  simp only [cut.mark_mirror]
  rw [show ∑ e, SiteCut.mark true (cut.reflectMark true e) U = ∑ e, SiteCut.mark true e U
    from Equiv.sum_comp d (fun e => SiteCut.mark true e U)]

#print axioms count
#print axioms all_slices
#print axioms all_pairs
#print axioms fixed

end Seam

end YMCS.Marked.FiniteLevel.Flow

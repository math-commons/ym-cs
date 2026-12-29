import StripLink
/-!
# Spatial normalization isolates the dependence on the time period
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

def coords (N : Shape) : Base N × Date N ≃ Site N where
  toFun x := Plane.join x.1 x.2
  invFun x := ((x 0,x 1),x 2)
  left_inv x := by rfl
  right_inv x := by funext i; fin_cases i <;> rfl

def area (N : Shape) : ℝ := Fintype.card (Base N)

lemma area_pos (N : Shape) : 0 < area N := by
  unfold area
  exact_mod_cast Fintype.card_pos

lemma split_volume (N : Shape) : Physical.V N = area N * (N 2).val := by
  unfold Physical.V BulkFree.volume area
  rw [← Fintype.card_congr (coords N),Fintype.card_prod,ZMod.card,Nat.cast_mul]

def row (β : ℝ) (t : Date N) (U : Torus.Field N) :=
  β / area N * ∑ x : Base N, ∑ i : Axis, SiteCut.mark true (Plane.join x t,i) U

lemma overwrite (d : EvenBox N) (x : Base N) (s t : Date N) :
    Seam.placeAt (seam d) t (Plane.join x s) = Plane.join x t := by
  funext i
  change Function.update (Plane.join (N:=N) x s) 2 (t+0) i = _
  rw [add_zero]
  fin_cases i <;> simp [Plane.join]

lemma strip_sum (d : EvenBox N) (t : Date N) (U : Torus.Field N) :
    Seam.strip (seam d) t U =
      ((N 2).val:ℝ) * ∑ x : Base N, ∑ i : Axis, SiteCut.mark true (Plane.join x t,i) U := by
  rw [Seam.strip_value,← Equiv.sum_comp (coords N),Fintype.sum_prod_type]
  simp only [coords,Equiv.coe_fn_mk,overwrite,sum_const,card_univ,ZMod.card,nsmul_eq_mul,
    ← Finset.mul_sum]

lemma slice_eq (d : EvenBox N) (t : Date N) (β : ℝ) (k : ℤ) (U : Torus.Field N) :
    Seam.slice (seam d) β k t U = row β t U - intensiveMean N k β := by
  rw [Seam.slice_value,strip_sum,row,intensiveMean,mul_sub,split_volume]
  have p := area_pos N
  have v : 0 < ((N 2).val:ℝ) := by positivity
  field_simp

lemma pair_eq (d : EvenBox N) (t : Date N) (β : ℝ) (k : ℤ) (U : Torus.Field N) :
    Seam.pair (seam d) β k t U =
      row β t U + row β (t+1) U - 2 * intensiveMean N k β := by
  rw [Seam.pair,ContinuousMap.add_apply,slice_eq,slice_eq]
  ring

#print axioms area_pos
#print axioms split_volume
#print axioms strip_sum
#print axioms slice_eq
#print axioms pair_eq

end YMCS.Marked.FiniteLevel.Flow.Strips

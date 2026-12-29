import FlowEnergy
/-!
# Exact reduction to one origin and three orientations on the signed torus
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

open FiveBox.SiteCut FiveBox.LocalDet Torus.Vacuum.Forest Torus.Rigid

def siteMean (k : ℤ) (N : Shape) (β : ℝ) :=
  ∑ i : Axis, mean k β ((0:Site N),i)

lemma translated (k : ℤ) (β : ℝ) (z : Site N) (i : Axis) :
    mean k β ((0:Site N),i) = mean k β (z,i) := by
  unfold mean
  rw [same_expectation (slide_law z) (fun U => density_slide _ U β k)
    (fun U => (SiteCut.mark true ((0:Site N),i) U:ℂ)) (Complex.continuous_ofReal.comp (mark_cont _ _))]
  have t : addr z 0 = z := zero_add _
  simp only [SiteCut.mark,↓reduceIte,face_slide,t]

theorem origin (k : ℤ) (N : Shape) (β : ℝ) :
    energySum k N β = BulkFree.volume N * siteMean k N β := by
  unfold energySum
  rw [show (∑ e : Place N, mean k β e) = ∑ z : Site N, ∑ i, mean k β (z,i)
    from Fintype.sum_prod_type _]
  simp only [← translated k β,sum_const,card_univ,nsmul_eq_mul]
  rfl

theorem site_cost (d : EvenBox N) {D c : ℝ} (p : Prices 1 D) (b : 4 ≤ β)
    (w : Mirror.Funded N β k D c) : |siteMean k N β| ≤ 6*exp c/β := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (s:=univ) (fun i _ => single_cost d p b w ((0:Site N),i))).trans_eq ?_
  simp only [sum_const,card_univ,Axis,Fintype.card_fin,nsmul_eq_mul]
  ring

#print axioms translated
#print axioms origin
#print axioms site_cost

end YMCS.Marked.FiniteLevel.Flow

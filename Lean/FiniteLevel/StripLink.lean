import StripSigned
import SeamChoice
/-!
# Link reflection is site reflection followed by a unit displacement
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

abbrev seam (d : EvenBox N) : SiteCut.Cut N :=
  ⟨2,0,(d 2).choose,(d 2).choose_spec⟩

lemma half (d : EvenBox (rect a b r r)) : (seam d).width = r+1 := by
  have t := (seam d).period_width
  change (rect a b r r 2).val = _ at t
  rw [LengthChange.count] at t
  omega

abbrev Date (N : Shape) := ZMod (N 2).val

def move (N : Shape) (s : Date N) : Site N := Pi.single 2 s

lemma link_addr (d : EvenBox N) (x : Site N) :
    LinkRP.reflectSite x = (seam d).image x + move N (-1) := by
  funext i
  by_cases h : i = 2
  · subst i
    change -(x 2)-1 = (seam d).image x 2 + (move N (-1)) 2
    rw [show (seam d).image x 2 = 0+0-x 2 from (seam d).image_same x]
    simp [move,sub_eq_add_neg]
  have w := (seam d).image_ne x h
  rw [LinkRP.reflected_space _ h,Pi.add_apply,w]
  simp [move,h]

lemma link_field (d : EvenBox N) (U : Torus.Field N) :
    LinkRP.reflectField U = (seam d).mirror (Rigid.slide (move N (-1)) U) := by
  funext e
  obtain ⟨x,i⟩ := e
  by_cases h : i = 2
  · subst i
    rw [LinkRP.time]
    have a : (seam d).image (Torus.step x 2) = (seam d).image x - Pi.single 2 1 :=
      eq_sub_of_add_eq ((seam d).image_back x)
    have y : LinkRP.reflectSite x - Pi.single 2 1 =
        (seam d).image (Torus.step x 2) + move N (-1) := by
      rw [link_addr d,a]
      abel
    rw [y]
    rfl
  rw [LinkRP.space _ _ h,(seam d).parallel _ _ h,link_addr d]
  rfl

lemma reflect_pair (d : EvenBox N) (t : Date N) (U : Torus.Field N) (β : ℝ) (k : ℤ) :
    Seam.pair (seam d) β k t (LinkRP.reflectField U) =
      Seam.mirror (seam d) (Seam.pair (seam d) β k (t+(1:Date N))) U := by
  rw [link_field d]
  change Seam.turn (seam d) (-1)
    (Seam.mirror (seam d) (Seam.pair (seam d) β k t)) U = _
  simp only [Seam.pair,map_add,Seam.backward,sub_neg_eq_add]

theorem identify (d : EvenBox N) (t : Date N) (β : ℝ) (k : ℤ) :
    (XJ.innerRP β k (fun U => ↑(Seam.pair (seam d) β k t U))
      (fun U => ↑(Seam.pair (seam d) β k t U))).re = Seam.lag (seam d) β k t := by
  rw [XJ.innerRP,Seam.lag,Seam.plain]
  simp only [reflect_pair,Complex.conj_ofReal,ContinuousMap.mul_apply,Complex.ofReal_mul]

#print axioms half
#print axioms link_addr
#print axioms link_field
#print axioms reflect_pair
#print axioms identify

end YMCS.Marked.FiniteLevel.Flow.Strips

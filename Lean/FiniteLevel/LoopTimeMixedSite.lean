import LoopTimeMixedBoundary
/-!
# Moving the reflection plane from link to site without changing the support assumptions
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

namespace Mixed
open Bath
open InfiniteBox (StateWord Plan Coordinates entry lattice doubled)
open ThermalBound (Scalar)
variable {C : Family} {l : ℕ} {μ : ℝ} {u : Ultrafilter Index} {Q₀ : ProbabilityMeasure TraceBox}

variable {n r : ℕ} (e : (N 2).val = endIndex n + 1) (g : XJ.Cut N r)

include g in
lemma in_half (x : Site N) (j : Axis) (h : (x 2).val < r+1) :
    (origin e).inside ((origin e).long j) x := by
  have d : (N 2).val = (origin e).width + (origin e).width := (origin e).period_width
  have p : (origin e).height x = (x 2).val := by
    change (x 2 - 0).val = _
    rw [sub_zero]
  rw [Cut.inside,p]
  have m : (N 2).val = r+1+r+1 := g
  cases (origin e).long j <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega

lemma early_near {F : Field N → ℂ} (h : XJ.Early g F) : NearSide (origin e) F := by
  intro B U V
  rw [← h.2,← h.2 ((origin e).paste B U U)]
  refine congrArg F (funext ?_)
  rintro ⟨x,j⟩
  cases j using Fin.lastCases
  · by_cases v : (x 2).val < r
    · rw [LinkRP.fill_slice g _ _ _ v,LinkRP.fill_slice g _ _ _ v]
      exact (origin e).paste_near _ _ _ _ _ (in_half e g x _ (by omega))
    simp only [LinkRP.fill,Fin.lastCases_last,dif_neg v]
  rename_i j
  by_cases v : (x 2).val < r+1
  · simp only [LinkRP.fill,Fin.lastCases_castSucc,dif_pos v]
    change (origin e).paste B U V (Plane.point g ((x 0,x 1),LinkRP.top r ⟨_,v⟩),j.castSucc) =
      (origin e).paste B U U (Plane.point g ((x 0,x 1),LinkRP.top r ⟨_,v⟩),j.castSucc)
    rw [LinkRP.point_at g x _ rfl]
    exact (origin e).paste_near _ _ _ _ _ (in_half e g _ _ v)
  simp only [LinkRP.fill,Fin.lastCases_castSucc,dif_neg v]

lemma address (x : Site N) :
    LinkRP.reflectSite (x + Plane.join 0 (-1)) = (origin e).image x := by
  funext j
  fin_cases j
  · rw [LinkRP.reflected_space _ (by decide),Cut.image_ne _ _ (by change (0:Axis) ≠ 2; decide)]
    change x 0 + 0 = x 0
    exact add_zero _
  · rw [LinkRP.reflected_space _ (by decide),Cut.image_ne _ _ (by change (1:Axis) ≠ 2; decide)]
    change x 1 + 0 = x 1
    exact add_zero _
  change -(x 2 + (-1))-1 = (origin e).image x (origin e).axis
  rw [Cut.image_same]
  change _ = 0 + 0 - x 2
  abel

lemma back_address (x : Site N) :
    (origin e).image (Torus.step x 2) = (origin e).image x - Pi.single 2 1 := by
  apply eq_sub_of_add_eq
  have h := (origin e).image_back x
  rw [← h]
  change _ = Torus.step ((origin e).image (Torus.step x 2)) 2
  funext i
  by_cases h : i = 2
  · subst i; simp [Torus.step]
  simp [Torus.step,h]

lemma time_eq (U : Field N) (x : Site N) :
    (origin e).mirror U (x,2) = (U ((origin e).image x - Pi.single 2 1,2))⁻¹ := by
  have h : (origin e).long 2 = true := rfl
  simp only [Cut.mirror,Cut.edge,Cut.foot,h,if_true]
  exact congrArg (fun y => (U (y,2))⁻¹) (back_address e x)

lemma space_eq (U : Field N) (x : Site N) (j : Axis) (z : j ≠ 2) :
    (origin e).mirror U (x,j) = U ((origin e).image x,j) := by
  have h : (origin e).long j = false := decide_eq_false z
  simp only [Cut.mirror,Cut.edge,Cut.foot,h,Bool.false_eq_true,↓reduceIte]

lemma mirror_link (U : Field N) :
    (origin e).mirror U = shiftBy (-1) (LinkRP.reflectField U) := by
  funext q
  obtain ⟨x,j⟩ := q
  by_cases z : j = 2
  · subst j
    have k := LinkRP.time U (x + Plane.join 0 (-1))
    rw [address e] at k
    exact (time_eq e U x).trans k.symm
  have k := LinkRP.space U (x + Plane.join 0 (-1)) z
  rw [address e] at k
  exact (space_eq e U x j z).trans k.symm

end Mixed

#print axioms Mixed.in_half
#print axioms Mixed.early_near
#print axioms Mixed.address
#print axioms Mixed.back_address
#print axioms Mixed.time_eq
#print axioms Mixed.space_eq
#print axioms Mixed.mirror_link

end YMCS.Torus.WilsonLoop.Time

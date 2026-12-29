import SeamDates
/-!
# Energy layers and their reflected support in the two open halves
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

def square (e : Place N) : Test N :=
  ⟨SiteCut.mark true e,mark_cont true e⟩

def strip (cut : SiteCut.Cut N) (t : Date cut) : Test N :=
  ∑ x : Site N, ∑ i : Axis, square (placeAt cut t x,i)

def adjust (N : Shape) (β : ℝ) (k : ℤ) (F : Test N) : Test N :=
  (β / V N) • (F - (energySum k N β) • (1 : Test N))

def slice (cut : SiteCut.Cut N) (β : ℝ) (k : ℤ) (t : Date cut) : Test N :=
  adjust N β k (strip cut t)

def pair (cut : SiteCut.Cut N) (β : ℝ) (k : ℤ) (t : Date cut) : Test N :=
  slice cut β k t + slice cut β k (t+1)

lemma strip_value (cut : SiteCut.Cut N) (t : Date cut) (U : Torus.Field N) :
    strip cut t U = ∑ x : Site N, ∑ i : Axis, SiteCut.mark true (placeAt cut t x,i) U := by
  simp only [strip,square,ContinuousMap.sum_apply,ContinuousMap.coe_mk]

lemma slice_value (cut : SiteCut.Cut N) (β : ℝ) (k : ℤ) (t : Date cut) (U : Torus.Field N) :
    slice cut β k t U = β / V N * (strip cut t U - energySum k N β) := by
  simp [slice,adjust]

lemma left (a : 0 < t.val) (b : t.val < cut.width) (β : ℝ) (k : ℤ) :
    Left cut (slice cut β k t) := by
  intro B U W
  rw [slice_value,slice_value,strip_value,strip_value]
  refine congrArg (fun z : ℝ => β / V N * (z - energySum k N β)) ?_
  refine sum_congr rfl fun x _ => sum_congr rfl fun i _ => cut.on_side true B U W ?_
  simp only [SiteCut.Cut.inner,SiteCut.Cut.zone,SiteCut.Cut.region,Bool.false_eq_true,if_false,if_true,
    SiteCut.Cut.inside,SiteCut.Cut.wall,locate]
  cases spans true i cut.axis <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega

lemma right (a : cut.width < t.val) (β : ℝ) (k : ℤ) :
    Left cut (mirror cut (slice cut β k t)) := by
  intro B U W
  rw [mirror_apply,mirror_apply,slice_value,slice_value,strip_value,strip_value]
  refine congrArg (fun z : ℝ => β / V N * (z - energySum k N β)) ?_
  refine sum_congr rfl fun x _ => sum_congr rfl fun i _ => ?_
  rw [cut.mark_mirror,cut.mark_mirror]
  refine cut.on_side true B U W ((cut.outer true (placeAt cut t x,i)).mpr ?_)
  simp only [SiteCut.Cut.zone,SiteCut.Cut.region,Bool.false_eq_true,if_false,SiteCut.Cut.inside,locate]
  omega

lemma Left.add (a : Left cut F) (b : Left cut G) : Left cut (F+G) := by
  intro B U W
  rw [ContinuousMap.add_apply,ContinuousMap.add_apply,a B U W,b B U W]

theorem paired (β : ℝ) (k : ℤ) (h : t ∉ edges cut) :
    Left cut (pair cut β k t) ∨ Left cut (mirror cut (pair cut β k t)) := by
  rw [pair,map_add]
  rcases either_date h with ⟨a,b,u,v⟩|⟨a,b⟩
  · exact Or.inl ((left a b β k).add (left u v β k))
  exact Or.inr ((right a β k).add (right b β k))

#print axioms strip_value
#print axioms slice_value
#print axioms left
#print axioms right
#print axioms paired

end Seam

end YMCS.Marked.FiniteLevel.Flow

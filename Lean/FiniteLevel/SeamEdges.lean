import SeamCenter
/-!
# Uniform first and second moments even at a reflection edge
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

def labelAt (cut : SiteCut.Cut N) (t : Date cut) (e : Place N) : Place N :=
  (placeAt cut t e.1,e.2)

lemma strip_as (cut : SiteCut.Cut N) (t : Date cut) :
    strip cut t = pack (labelAt cut t) := by
  rw [pack,Fintype.sum_prod_type]
  rfl

lemma reverse_as (cut : SiteCut.Cut N) (t : Date cut) :
    mirror cut (strip cut t) = pack (cut.reflectMark true ∘ labelAt cut t) := by
  rw [strip_as,pack,pack,map_sum]
  refine sum_congr rfl fun e _ => ?_
  ext U
  exact cut.mark_mirror true _ U

lemma reverse_slice (cut : SiteCut.Cut N) (t : Date cut) (β : ℝ) (k : ℤ) :
    mirror cut (slice cut β k t) =
      adjust N β k (pack (cut.reflectMark true ∘ labelAt cut t)) := by
  rw [slice,adjust,map_smul,map_sub,map_smul,map_one,reverse_as,adjust]

lemma all_edges (cut : SiteCut.Cut N) (t : Date cut) (z : 0 < β)
    (v : Budget β k c Y) (h : |energySum k N β| ≤ rate N β c) :
    ‖probe β k Y (pair cut β k t)‖ ≤ 24 * exp c := by
  rw [pair,slice,slice,strip_as,strip_as,map_add]
  exact (norm_add_le _ _).trans ((add_le_add (v.adjusted h z _) (v.adjusted h z _)).trans_eq
    (by ring))

lemma slice_pair (cut : SiteCut.Cut N) (t s : Date cut)
    (d : EvenBox N) (p : Prices 1 D) (b : 4 ≤ β) (w : Mirror.Funded N β k D c) :
    ‖probe β k 1 (slice cut β k t * mirror cut (slice cut β k s))‖ ≤ 180 * exp c ^ 2 := by
  rw [reverse_slice,slice,strip_as]
  exact adjusted_pair d p b w _ _

lemma edge_form (cut : SiteCut.Cut N) (t : Date cut)
    (d : EvenBox N) (p : Prices 1 D) (b : 4 ≤ β) (w : Mirror.Funded N β k D c) :
    |form cut β k (pair cut β k t)| ≤ 720 * exp c ^ 2 := by
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [pair,map_add,add_mul,mul_add,mul_add,map_add,map_add,map_add]
  have a := slice_pair cut t t d p b w
  have g := slice_pair cut t (t+1) d p b w
  have l := slice_pair cut (t+1) t d p b w
  have u := slice_pair cut (t+1) (t+1) d p b w
  exact (norm_add_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add a g))
    ((norm_add_le _ _).trans (add_le_add l u))).trans_eq (by ring))

#print axioms strip_as
#print axioms reverse_as
#print axioms all_edges
#print axioms slice_pair
#print axioms edge_form

end Seam

end YMCS.Marked.FiniteLevel.Flow

import LoopTimeTowerLaws
/-!
# Tracked clover states on the open side of the joint reflection plane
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

abbrev SiteField (i : Index) := Field (Bath.volume i)
def half (i : Index) := BoxControl.cut i.2 (InfiniteBox.large i.1)

lemma split (i : Index) : XJ.Cut (Bath.volume i) (half i) :=
  LengthChange.count (BoxControl.full i.2 (InfiniteBox.large i.1))
    (BoxControl.full i.2 (InfiniteBox.large i.1)) _ _

structure Local where
  source : StateWord
  sites : Coordinates source.count
  tracks : InfiniteBox.Tracks source.data sites

namespace Local
variable (x y : Local)

def basic (p : StateWord) : Local :=
  ⟨p,InfiniteBox.round p.data,InfiniteBox.round_tracks _⟩

def fn (l : ℕ) (i : Index) : SiteField i → ℂ :=
  entry i.2 l x.source.data (lattice (Bath.volume i) x.sites i.2)

lemma cont (l : ℕ) (i : Index) : Continuous (x.fn l i) := InfiniteBox.entry_cont ..

lemma margin (j : Fin x.source.count) :
    ∀ᶠ i in tower, LinkRP.margin (half i) 2 (lattice (Bath.volume i) x.sites i.2 j) := by
  have q := x.source.upper.2 j
  have h : Tendsto (fun n => (InfiniteBox.large n:ℝ)/3) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (fun n => show id n ≤ InfiniteBox.large n by
        unfold InfiniteBox.large id; omega) tendsto_id)).atTop_div_const (by norm_num)
  refine eventually_curry_iff.mpr ?_
  filter_upwards [h.eventually (eventually_gt_atTop (x.source.data.pos j 2))] with n y
  let d := InfiniteBox.large n
  have p : 0 < d := by unfold d InfiniteBox.large;omega
  have v := x.tracks j 2
  have j₁ := (Orbit.ticks_limit BoxControl.shrinks (by norm_num : (0:ℝ)<1/3)).mul_const (d:ℝ)
  have v₁ := v.add (BoxControl.shrinks.mul_const 3)
  rw [zero_mul,add_zero] at v₁
  have v₂ := BoxControl.shrinks.mul_const 1
  rw [zero_mul] at v₂
  filter_upwards [v₂.eventually_lt v q,v₁.eventually_lt j₁ (by unfold d; linarith)] with w a b
  let z := x.sites w j 2
  change w.a * 1 < w.a * (z:ℝ) at a
  change w.a * (z:ℝ) + w.a * 3 < w.a * (BoxControl.unit w:ℝ) * d at b
  have k : 1 < z := by exact_mod_cast (mul_lt_mul_iff_right₀ w.pos).mp a
  rw [← mul_add,mul_assoc] at b
  have f : z + 3 < (BoxControl.unit w:ℤ)*d := by exact_mod_cast (mul_lt_mul_iff_right₀ w.pos).mp b
  have e : (Bath.volume (n,w) 2).val = half (n,w)+1+half (n,w)+1 := split _
  have g := ZMod.val_intCast (n:=(Bath.volume (n,w) 2).val) z
  have b₀ : (BoxControl.unit w:ℤ)*d = (half (n,w):ℤ)+1 := by
    exact_mod_cast (BoxControl.cut_eq w p).symm
  rw [Int.emod_eq_of_lt (by omega) (by omega)] at g
  change 2 ≤ (z : Stamp (Bath.volume (n,w))).val ∧
    (z : Stamp (Bath.volume (n,w))).val+2 < half (n,w)
  omega

lemma early (l : ℕ) : ∀ᶠ i in tower, XJ.Early (split i) (x.fn l i) := by
  filter_upwards [eventually_all.mpr x.margin] with i g
  exact ⟨x.cont _ _,InfiniteBox.entry_early (split i) g i.2 l x.source.data⟩

end Local

end Mixed

#print axioms Mixed.split
#print axioms Mixed.Local.cont
#print axioms Mixed.Local.margin
#print axioms Mixed.Local.early

end YMCS.Torus.WilsonLoop.Time

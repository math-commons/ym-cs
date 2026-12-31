import ParityCarrySnap
import JetLagField
import LiftCorner
/-!
# Transport costs at an arbitrary lattice site

An address on the original grid determines the same parents along
every classical lift, independent of the fractional coordinates used.
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Vacuum Torus.Cells Torus.Vacuum.Slice
open Torus.Vacuum.Slice.Continuation Torus.Vacuum.Comparison
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.MarkedIntegral (Bounded)
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.HighForm.Series Real
open YMCS.SignedCover.TiltDisk

namespace Carry
variable {l : ℕ+} {τ : ℝ} {p : Setup l τ 1}
open Cluster PairStep PairStep.Inherited YMCS.Curvature.Scales
variable {r : Rule p} {X : Locations 2} {z ρ : ℝ} {initial : Frame r X z → Prop}
  {P : Controls} {s : Sample} {h : History 1 P z s}
open YMCS.Curvature.Block
open Torus.ParityClover.Bare
local notation "Roll" => YMCS.Curvature.Block.Route
open Torus.Prediction
open Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Moving
open Torus.ParityClover
variable {N : Shape} {α : ℝ}
namespace Phase
open YMCS.SpatialCost
variable {d : Frame r X z} {x : Site d.grid} {f g : Field d.grid → ℂ} {b c : ℝ}

def pin (x : Site N) : Locations 2 := fun _ i => (x i).val / ((N i).val:ℝ)

lemma at_pin (x : Site N) : address N (pin x) 0 = x := by
  funext i
  exact Grid.snap_exact _ _

lemma descend {M : Shape} {D : Field M → ℝ} {β : ℝ} {C : Field N → Field M}
    {j : ℕ} (a : Arc p D β C j) (U V : Locations 2)
    (e : address M U 0 = address M V 0) :
    address N U 0 = address N V 0 := by
  induction a with
  | stop => exact e
  | cons edge tail ih =>
    apply ih
    rw [← address_parent l _ U,← address_parent l _ V,e]

structure Local (d : Frame r X z) (x : Site d.grid) (f : Field d.grid → ℂ) (b : ℝ) : Prop where
  fixed : GaugeFixed f
  cost : Runs p r.a d.action d.scale (pin x) 0 f b

lemma Local.rated (a : Local d x f b) (h : r.a ≤ d.scale) : Rated p x f b := by
  simpa only [at_pin] using a.cost.here h

lemma Local.relax (a : Local d x f b) (h : b ≤ c) : Local d x f c :=
  ⟨a.fixed,a.cost.weaken h⟩

lemma Local.add (a : Local d x f b) (t : Local d x g c) :
    Local d x (fun V => f V + g V) (b+c) :=
  ⟨fun m U => by rw [a.fixed m U,t.fixed m U],a.cost.sum t.cost⟩

lemma local_zero (x : Site d.grid) : Local d x (fun _ => 0) 0 := by
  refine ⟨fun _ _ => rfl,⟨?_⟩⟩
  intro M T i _ _
  refine ⟨0,0,?_,?_⟩
  · rw [zeroCost,zero_div]
  intro u _ _
  simp

lemma Local.sum {ι : Type} {F : ι → Field d.grid → ℂ} (J : Finset ι)
    (h : ∀ i ∈ J, Local d x (F i) b) :
    Local d x (fun V => ∑ i ∈ J, F i V) (J.card*b) := by
  induction J using Finset.induction_on with
  | empty => simpa using local_zero (d:=d) x
  | @insert i J hi ih =>
    have e := (h i (mem_insert_self _ _)).add
      (ih (fun j a => h j (mem_insert_of_mem a)))
    simpa only [sum_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,
      add_mul,one_mul,add_comm] using e

#print axioms at_pin
#print axioms descend
#print axioms Local.rated
#print axioms Local.sum
end Phase
end Carry
end YMCS.Marked.XJ.Match.Compatible
end

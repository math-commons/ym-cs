import LinkIndependent

/-!
# Separation of the actual rounded clover stencils on periodic grids
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart Torus.Bridge.Strip
open YMCS.StripPrice YMCS.StripPrice.Cut
variable {α : Type} {H : Filter α} {w : α → Mesh 1}

open GapContinuation
variable {n : ℕ} {X : Samples n} {P : Fin n → Label} {k : ℤ}
variable {l m : ℕ+} {h b F G τ V : ℝ} {D : ℝ → ℂ} {L : Period}
variable {M : Shape} {A : Locations n}

open Cross Cross.Gram Cross.Gram.Board Cross.Gram.Board.Mobile
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover renaming observed → outputLaw, fraction → windowFraction
open YMCS.Torus.Vacuum.Comparison
variable {a : ℝ} {N : Shape}

open Real
variable {I J : Laws M} {x y c R B E D₀ : ℝ}

open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Torus.ObservationGrid YMCS.Depth
variable {p : Setup l τ k} {γ ξ d C W : ℝ} {j : ℕ}

open YMCS.Torus.Cells
variable {s : ℝ} {I₀ J₀ : Laws (Cells.fine l M)} {S : CapScheme l τ k}

open YMCS.Torus.Vacuum.Slice YMCS.Torus.Prediction Angular
open YMCS.Torus.Vacuum.Slice renaming normal → noiseNorm, normal_pos → noiseNorm_pos, kernel → noiseKernel
open ProbabilityTheory
open scoped ENNReal
variable {f g : Field M → ℂ} {U : Field (Cells.fine l M)}

open YMCS.Ward.Path
variable {δ : ℝ}


lemma snap_units (q : ℕ+) (x : ℝ) :
    |(↑(snap q x).val:ℝ) + ⌊x⌋*q.val - x*q.val| ≤ 1 := by
  have t : 0 < (q.val:ℝ) := Nat.cast_pos.mpr q.pos
  have y := (le_div_iff₀ t).mp (snap_error q x)
  rwa [← abs_of_pos t,← abs_mul,abs_of_pos t,sub_mul,add_mul,div_mul_cancel₀ _ t.ne'] at y

lemma snap_distance (q : ℕ+) (x y : ℝ) :
    circular (x-y) * q.val ≤ ((snap q x-snap q y).valMinAbs.natAbs:ℝ) + 2 := by
  let d := (snap q x-snap q y).valMinAbs
  have h : (q.val:ℤ) ∣ ((snap q x).val:ℤ)-(snap q y).val-d := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [Int.cast_sub,Int.cast_natCast,ZMod.natCast_zmod_val,d,ZMod.coe_valMinAbs,sub_self]
  obtain ⟨k,v⟩ := h
  have t : ((snap q x).val:ℝ)-(snap q y).val-d = (q.val:ℝ)*k := by exact_mod_cast v
  have b : |(d:ℝ)| = (d.natAbs:ℝ) := by simp
  by_contra! a
  have p := (circular_cost (Nat.cast_pos.mpr q.pos : (0:ℝ) < q.val)).mp a
    (⌊x⌋-⌊y⌋+k)
  rw [Int.cast_add,Int.cast_sub] at p
  have g := abs_le.mp (snap_units q x)
  have e := abs_le.mp (snap_units q y)
  have z := abs_le.mp b.le
  change (d.natAbs:ℝ)+2 < _ at p
  apply (not_le_of_gt p)
  apply abs_le.mpr
  constructor <;> linarith only [z.1,z.2,g.1,g.2,e.1,e.2,t]

def address (M : Shape) (A : Locations n) (i : Fin n) : Site M :=
  fun a => snap (M a) (A i a)

def stencilLinks (M : Shape) (A : Locations n) (i : Fin n) :=
  univ.filter fun e : Site M × Axis => dist (locate e.1) (locate (address M A i)) ≤ 3

lemma uses_stencil (M : Shape) (A : Locations n) (P : Fin n → Label) (i : Fin n) :
    UsesLinks (stencilLinks M A i) (fieldAt M A P i) := by
  intro U V q
  exact tensor_local (y:=address M A i)
    (fun x a z => q (x,a) (mem_filter.mpr ⟨mem_univ _,z⟩)) _ _

lemma snapped_gap (a : 0 < F) (h : ClearAt (periods M F,A) δ)
    {i j : Fin n} (w : i ≠ j) :
    δ*F/4 < dist (locate (address M A i)) (locate (address M A j)) + 2 := by
  obtain ⟨d,e⟩ := h i j w
  have t : δ*F/4 < circular (A i d-A j d)*(M d).val := by
    change δ < circular (A i d-A j d)*(4/F*(M d).val) at e
    field_simp at e
    linarith
  have q := (actualGrid M).2 (address M A j) (address M A i) d
  exact (t.trans_le (snap_distance _ _ _)).trans_le (add_le_add_left q _)

def Apart (M : Shape) (A : Locations n) :=
  ∀ i j, i ≠ j → Disjoint (stencilLinks M A i) (stencilLinks M A j)

lemma stencils_apart (a : 0 < F) (h : ClearAt (periods M F,A) δ)
    (e : 32 ≤ δ*F) : Apart M A := by
  intro i j w
  apply disjoint_left.mpr
  intro k x y
  have t := dist_triangle_left (locate (address M A i)) (locate (address M A j)) (locate k.1)
  have g := (mem_filter.mp x).2
  have m := (mem_filter.mp y).2
  linarith only [t,g,m,e,snapped_gap a h w]

lemma grids_apart (v : 1 < l.val) (a : 0 < F) (h : (periods M F,A) ∈ separated n) :
    ∀ᶠ j : ℕ in atTop, Apart (meshSteps l j M) A := by
  obtain ⟨δ,p,z⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).and
    ((clear_eventually h).filter_mono nhdsWithin_le_nhds)).exists
  have t := (tendsto_pow_atTop_atTop_of_one_lt
    (show (1:ℝ) < l.val by exact_mod_cast v)).const_mul_atTop (mul_pos p a)
  filter_upwards [t.eventually (eventually_ge_atTop 32)] with j e
  refine stencils_apart (F:=F*l.val^j) (δ:=δ) (by positivity) ?_ ?_
  · rwa [same_periods]
  rwa [← mul_assoc]

#print axioms snap_units
#print axioms snap_distance
#print axioms uses_stencil
#print axioms snapped_gap
#print axioms stencils_apart
#print axioms grids_apart

end YMCS.Marked.XJ.Match.Compatible

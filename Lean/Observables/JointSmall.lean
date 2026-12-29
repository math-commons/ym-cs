import JointVertices

/-!
# An exact criterion for the continuum target on two compatible refinement grids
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


lemma GridTests.sampled (a : 1 < l.val) (p : 0 < F)
    (h : X ∈ separated n) (x : ∀ i, X.1 i < b)
    (v : GridTests l k P b) : Sampled l k P X F := by
  have u := stencil_periods a p h.1
  have d : ∀ᶠ j in atTop, ∀ i, periods (stencil l F X.1 j) (F*l.val^j) i < b := by
    rw [eventually_all]
    exact fun i => (tendsto_pi_nhds.mp u i).eventually (gt_mem_nhds (x i))
  refine d.frequently.mono fun j r =>
    v _ (stencil_ge l F X.1 j) _ (by positivity) r _
      (grid_clear h (by positivity) _)

lemma SmallCentered.grids (a : 1 < l.val) (c : SmallCentered k) : SmallGrids l k := by
  intro n r P
  obtain ⟨b,p,v⟩ := c n r P
  refine ⟨b,p,?_⟩
  intro M g F f y A h
  obtain ⟨z,d⟩ := v _ h (y 0) (y 1) (y 2)
  exact ⟨z,d.comp (round_limit (X:=(periods M F,A)) h.1 (grid_periods a f g)
    (A:=fun _ => A) tendsto_const_nhds)⟩

theorem grids_to_centered (a : 1 < l.val) (o : Odd l.val) (d : 1 < m.val)
    (r : Nat.Coprime l.val m.val) (v : SmallGrids l k) (w : SmallGrids m k) :
    SmallCentered k := by
  intro n t P
  obtain ⟨b,p,y⟩ := v n t P
  obtain ⟨h,q,z⟩ := w n t P
  refine ⟨min b h,lt_min p q,?_⟩
  intro X f i j g
  have s (e : Axis) : X.1 e < min b h := by fin_cases e <;> assumption
  refine compatible_value (v.control o a) f (by omega) a d r ?_ ?_
  · intro F c
    exact y.sampled a (zero_lt_one.trans_le c.1) f (fun u => lt_of_lt_of_le (s u) (min_le_left _ _))
  exact z.sampled d zero_lt_one f (fun u => lt_of_lt_of_le (s u) (min_le_right _ _))

theorem compatible_construction {g R : ℝ} (k : ℤ) (p : 0 < g) (q : 0 < R)
    (a : 1 < l.val) (o : Odd l.val) (d : 1 < m.val) (r : Nat.Coprime l.val m.val) :
    FixedTorusLimit g k R ↔ SmallGrids l k.natAbs ∧ SmallGrids m k.natAbs := by
  rw [centered_small_construction k p q]
  exact ⟨fun z => ⟨SmallCentered.grids a z,SmallCentered.grids d z⟩,
    fun z => grids_to_centered a o d r z.1 z.2⟩

#print axioms GridTests.sampled
#print axioms SmallCentered.grids
#print axioms grids_to_centered
#print axioms compatible_construction

end YMCS.Marked.XJ.Match.Compatible

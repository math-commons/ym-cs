import DepthIdentify

/-! The signed scalar limit for the actual compact Wilson regulator.
The auxiliary positive parameter is used only in the two chosen
block constructions. No mark, continuum field limit, or gap is asserted. -/

set_option autoImplicit false
namespace YMCS.Descent
open Torus Torus.ObservationGrid
open Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover

theorem partition_limit (k : ℤ) : PartitionLimit k := by
  obtain ⟨l,m,r,s,P,Q,R,V,W,b,d,E,E',H,H',_,_,_,_,_,_,_,tr,ts,h⟩ :=
    jet_reduction (τ := 1) zero_lt_one k
  exact h (tr.tested_jets zero_lt_one) (ts.tested_jets zero_lt_one)

theorem unmarked (k : ℤ) {R g : ℝ} (hR : 0 < R) (hg : 0 < g) :
    ∃ F, Returns (thermalNode (R := R)) (partition g k) sizes F ∧
      ∀ L ∈ sizes, (F L).im = 0 ∧ 0 < (F L).re :=
  partition_limit k hR hg

end YMCS.Descent

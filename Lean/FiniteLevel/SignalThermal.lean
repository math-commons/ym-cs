import SignalEquivalence
/-!
# The three thermal readings with exactly the same cutoff as the pair and octet
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset

namespace CapSignal
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong
open InfiniteBox.FiniteRead.Fusion.Strong.Eight
open XJ.Match.Cross.Gram.Board (Vertex)
open SiteCut
variable {l n : ℕ} {d : ℝ} {c : Free.Span}

open LocalDet Vacuum.Forest SiteCut.MomentCap
open ConvexMesh SingleCut

lemma log_limit {W : ℕ → Shape} {β : ℕ → ℝ} (h : Refinement W β) (k : ℤ) :
    Tendsto (fun j => logCapped (W j) (β j) k (ramp (radiusAt 8 (β j))) -
      log (Z (W j) (β j) k).re) atTop (𝓝 0) := by
  obtain ⟨D,p⟩ := prices (show (0:ℝ) < 1 by norm_num)
  obtain ⟨C,v⟩ := h.size
  apply approach_log h.grows
  refine SiteCut.approach (r:=fun j => radiusAt 8 (β j)) p h.even h.grows
    ((request_top 0).comp h.grows) ?_ ?_
  · filter_upwards [v,h.grows.eventually (payment (by decide : 0 ≤ 8) k D C)] with i a b
    exact b _ a
  filter_upwards [h.grows.eventually (eventually_gt_atTop 1)] with i u
  exact ramp_bad (radius_pos 8 u)

def logs (B : Schedule) (l j : ℕ) : Logs := fun s =>
  logCapped (B.lattice s j) (B.coupling j) l (ramp (radiusAt 8 (B.coupling j)))

lemma box_limit (B : Schedule) (a : Even B.H) (l : ℕ) (s : Shape3) :
    Tendsto (fun j => logs B l j s - B.logs l j s) atTop (𝓝 0) :=
  log_limit (B.refinement a s) l

section
variable (B : Schedule) (a : Even B.H) (l : ℕ)
include a


lemma multiplicity_limit :
    Tendsto (fun j => multiplicityLog (logs B l j) - multiplicityLog (B.logs l j))
      atTop (𝓝 0) := by
  have h := ((box_limit B a l (1,4,4)).const_mul 2).sub (box_limit B a l (2,4,4))
  rw [mul_zero,sub_zero] at h
  refine h.congr' (Eventually.of_forall fun j => ?_)
  unfold multiplicityLog headLog readings
  ring

lemma drop_limit :
    Tendsto (fun j => timeLoss (logs B l j) 4 4 - timeLoss (B.logs l j) 4 4)
      atTop (𝓝 0) := by
  have h := ((box_limit B a l (4,4,4)).sub
    ((box_limit B a l (2,4,4)).const_mul 3)).add ((box_limit B a l (1,4,4)).const_mul 2)
  simp only [mul_zero,sub_zero,add_zero] at h
  refine h.congr' (Eventually.of_forall fun j => ?_)
  unfold timeLoss
  ring

end
end CapSignal

#print axioms CapSignal.log_limit
#print axioms CapSignal.box_limit
#print axioms CapSignal.multiplicity_limit
#print axioms CapSignal.drop_limit

end FiveBox
end YMCS.Marked.FiniteLevel

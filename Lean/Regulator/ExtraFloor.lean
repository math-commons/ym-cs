import RealFloor

open Finset
open scoped ComplexConjugate Classical
namespace YMCS.Torus.Schur.Window
open YMCS.Torus.Cells AliasStrip IntervalSymbol Aliases MeshCauchy
noncomputable section
variable {M : Shape} {l : ℕ+} {q : Mode M} {k i : Axis} {m : Index} {z : ℂ}

namespace Datum
variable (x : Datum) (τ : ℝ)

lemma pair_floor (l : ℕ+) (q : Mode M) (k i : Axis) (hm : m ∈ (actual l q).labels) :
    Floor (coef l q k i m 0) 0 := by
  unfold coef
  rw [line_zero]
  change Floor (IntervalSymbol.pair (actual l q) m i) 0
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hm
  rw [pair_mesh l q i p hp]
  exact Floor.sq _

lemma tail_floor (l : ℕ+) (q : Mode M) (k i : Axis) :
    Floor (bareTail l q k i 0) 0 := by
  refine Floor.sum₀ (fun b hb => (pair_floor l q k i (mem_of_mem_erase hb)).mul₀ ?_)
  apply Floor.inv₀
  rw [line_zero]
  exact Floor.sum₀ (fun _ _ => Floor.lap _)

lemma extra_floor (h : 0 ≤ τ) (i : Axis) : Floor (x.extra τ 0 i) 0 := by
  unfold extra drift
  simpa only [add_zero] using (tail_floor x.n x.q x.dir i).add ((show Floor (τ:ℂ) 0 from ⟨τ,h,rfl⟩).mul₀
    (Floor.sum₀ (fun j (_ : j ∈ range x.d) => Floor.sum₀ (fun m (h : m ∈ (actual (x.a j) x.q).labels) => pair_floor _ _ x.dir i h))))

lemma tile_floor (i : Axis) : Floor (x.tile 0 i) 0 := by
  rw [tile,v_zero]
  exact Floor.mul₀ ⟨(x.n.val:ℝ)^2,sq_nonneg _,by simp⟩ (Floor.lap _)

lemma ratio_floor (i : Axis) : Floor (x.ratio 0 i) (1/4) := by
  exact ⟨_,show 1/4 ≤ ‖digit x.n.val (x.v 0 i)‖^2 by nlinarith [large x i],ratio_zero x i⟩

end Datum
end
end YMCS.Torus.Schur.Window

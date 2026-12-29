import RayCoordinates
import PeriodMoving
set_option autoImplicit false
open Real Finset Filter
open scoped Topology Classical
namespace YMCS.Torus.ObservationGrid
noncomputable section
open Refinements
variable {l : ℕ+} {R g b s : ℝ} {k : ℤ} {L : Period}

lemma node (R b s : ℝ) (L : Period) :
    Tendsto thermalNode (path R b L s) (𝓝 (0,L)) :=
  (show Tendsto thermalNode (approach (thermalNode (R := R)) L) (𝓝 (0,L))
    from tendsto_comap).mono_left (finer _ _ _ _ _)

lemma ref_limit (R b s : ℝ) (L : Period) :
    Tendsto (fun r : Mesh R => r.a*r.ref.val) (path R b L s) (𝓝 R) := by
  have a : Tendsto (fun r : Mesh R => r.a/2) (path R b L s) (𝓝 0) := by
    have e : Tendsto (fun r : Mesh R => r.a) (path R b L s) (𝓝 0) :=
      (node R b s L).fst_nhds
    simpa using e.div_const 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (g := fun r : Mesh R => R-r.a/2) (h := fun r : Mesh R => R+r.a/2)
    (by simpa using a.const_sub R) (by simpa using a.const_add R)
    (fun r => ?_) (fun r => ?_)
  · change R-r.a/2 ≤ r.a*r.ref.val
    linarith only [(abs_le.mp r.nearest).1]
  · change r.a*r.ref.val ≤ R+r.a/2
    linarith only [(abs_le.mp r.nearest).2]

lemma side_limit (u : 0 < log l.val) (s : ℝ)
    {U : Mesh R → Shape} {P : Period}
    (p : ∀ a, Tendsto (fun r => r.a*(U r a).val) (path R (log l.val) L s) (𝓝 (P a))) :
    ShortTrace.RatioLimit l (depth (log l.val) s) U
      (path R (log l.val) L s) (fun a => P a * exp s) := by
  intro a
  refine ((p a).mul (scale_limit u s R L).rexp).congr ?_
  intro r
  rw [exp_scale]
  have := r.pos
  field_simp

lemma ratio (r : Mesh R) :
    volumeRatio r = Vacuum.Forest.count r.sides / Vacuum.Forest.count (cube r.ref) := by
  rw [volumeRatio,Bridge.Chart.count_three,Bridge.Chart.count_three]
  simp only [lengths,Axis,Fin.prod_univ_three,cube]
  have := r.pos
  field_simp

end
end YMCS.Torus.ObservationGrid

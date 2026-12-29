import PriceScaleRead
set_option autoImplicit false
open Real Finset Filter
open scoped Topology Classical
namespace YMCS.Torus.ObservationGrid
noncomputable section
open Refinements
variable {l : ℕ+} {R g b s : ℝ} {k : ℤ} {L : Period}

open Bridge.Chart ShortTrace
variable {a : ℕ → ℝ} {w : ℕ → ℝ} {f h : Period → ℝ} {x y t : ℝ} {m : ℕ}

lemma reference_position (R : ℝ) (L : Period) :
    Tendsto (fun r : Mesh R => r.a*r.ref.val) (approach thermalNode L) (𝓝 R) := by
  have h : Tendsto thermalNode (approach (thermalNode (R := R)) L) (𝓝 (0,L)) :=
    tendsto_comap
  have q := h.fst_nhds.div_const 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (g := fun r : Mesh R => R-r.a/2) (h := fun r : Mesh R => R+r.a/2)
    (by simpa [thermalNode] using q.const_sub R) (by simpa [thermalNode] using q.const_add R)
    (fun r => ?_) (fun r => ?_)
  · linarith only [(abs_le.mp r.nearest).1]
  · linarith only [(abs_le.mp r.nearest).2]

lemma TrueLimit.returned (u : TrueLimit g k f) (p : 0 < g) (q : 0 < t)
    (s : 0 < R) (v : L ∈ sizes) :
    Tendsto (partition t k) (approach (thermalNode (R := R)) L)
      (𝓝 (change (f ∘ magnify g t) R L : ℂ)) := by
  have h : Tendsto thermalNode (approach (thermalNode (R := R)) L) (𝓝 (0,L)) :=
    tendsto_comap
  have d := u.read (L := L) (U := Mesh.sides) (R := R)
    p q v (fun i => tendsto_pi_nhds.mp h.snd_nhds i)
  have e := u.read (L := L) (U := fun r : Mesh R => cube r.ref) p q
    (P := refPeriod R) (fun _ => s) (fun _ => reference_position R L)
  have z := d.sub ((relative_volume s L).mul e)
  refine (Complex.continuous_ofReal.continuousAt.tendsto.comp z.rexp).congr fun r => ?_
  have a := renormalize t k r (bulkPrice (bare k (beta t r.a)))
  change (↑(exp (_ - _)) : ℂ) = _
  rw [subtract_log (positive_trace k) q,← a]
  rfl

end
end YMCS.Torus.ObservationGrid

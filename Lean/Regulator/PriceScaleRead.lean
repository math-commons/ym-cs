import PriceAll
set_option autoImplicit false
open Real Finset Filter
open scoped Topology Classical
namespace YMCS.Torus.ObservationGrid
noncomputable section
open Refinements
variable {l : ℕ+} {R g b s : ℝ} {k : ℤ} {L : Period}

open Bridge.Chart ShortTrace
variable {a : ℕ → ℝ} {w : ℕ → ℝ} {f h : Period → ℝ} {x y t : ℝ} {m : ℕ}

def magnify (g t : ℝ) (L : Period) : Period := fun j => (t/g)*L j

lemma mag (p : 0 < g) (q : 0 < t) (v : L ∈ sizes) : magnify g t L ∈ sizes :=
  fun j => mul_pos (div_pos q p) (v j)

theorem TrueLimit.read (u : TrueLimit g k f) (p : 0 < g) (q : 0 < t)
    {U : Mesh R → Shape} {P : Period} (v : P ∈ sizes)
    (z : ∀ j, Tendsto (fun r => r.a*(U r j).val)
      (approach (thermalNode (R := R)) L) (𝓝 (P j))) :
    Tendsto (fun r => extra (bare k (beta t r.a)) (U r))
      (approach (thermalNode (R := R)) L) (𝓝 (f (magnify g t P))) := by
  let w := fun r : Mesh R => ((⟨(t/g)*r.a,mul_pos (div_pos q p) r.pos⟩,U r) : Input)
  have a : Tendsto thermalNode (approach (thermalNode (R := R)) L) (𝓝 (0,L)) :=
    tendsto_comap
  have d : Tendsto (fun r : Mesh R => (t/g)*r.a) (approach thermalNode L) (𝓝 0) := by
    simpa [thermalNode] using a.fst_nhds.const_mul (t/g)
  have h : Tendsto w (approach thermalNode L) (approach barePeriods (magnify g t P)) := by
    apply tendsto_comap_iff.mpr
    have b : Tendsto (fun r => sides ((t/g)*r.a) (U r))
        (approach thermalNode L) (𝓝 (magnify g t P)) := by
      refine tendsto_pi_nhds.mpr fun j => ((z j).const_mul _).congr (fun r => ?_)
      exact (mul_assoc _ _ _).symm
    exact d.prodMk_nhds b
  refine ((u _ (mag p q v)).comp h).congr fun r => ?_
  change extra (bare k (beta g (t/g*r.a))) (U r) = _
  rw [show beta g (t/g*r.a) = beta t r.a by unfold beta; have := r.pos; field_simp]

end
end YMCS.Torus.ObservationGrid

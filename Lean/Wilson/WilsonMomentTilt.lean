import WilsonMomentExtract
/-!
# Every shifted measure represents one common midpoint and all smaller offsets
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

variable {n : ℕ} {F : ℕ → ℝ}
open Time.Beam
open scoped ENNReal NNReal
variable {G : ℝ → ℝ} {θ s t δ x : ℝ} {m : ℕ}

variable {D : ∀ n, Atoms n} {μ ν : FiniteMeasure Band} {f : Filter ℕ}

variable [NeBot f] (a : f ≤ atTop)
    (mid : Tendsto (Family D 0) f (𝓝 μ))
    (tilt : Tendsto (Family D (point δ)) f (𝓝 ν))

include a mid tilt in
theorem relate (p : 0 < δ) (u : 0 ≤ s) : heat μ s = heat ν (δ+s) := by
  have k := moving (add_pos_of_pos_of_nonneg p u) tilt
    (((round_limit p.le).add_const s).mono_left a)
  refine tendsto_nhds_unique (heat_tendsto mid u) (k.congr ?_)
  intro n
  exact (D n).shift_law _ _

include a tilt in
theorem expose (g : Interior θ G) (d : Grids G D) (e : 0 ≤ t) (b : t < δ) (q : δ < 1/2) :
    heat ν (δ+t) + heat ν (δ+ -t) = 2*(G (1/2-t)-1) := by
  have p := e.trans_lt b
  have s := round_limit p.le
  have r := round_limit e
  have h₁ := moving (add_pos_of_pos_of_nonneg p e) tilt ((s.add r).mono_left a)
  have h₂ := moving (show 0 < δ+ -t by linarith) tilt ((s.add r.neg).mono_left a)
  exact tendsto_nhds_unique (h₁.add h₂) ((displayed g d e (b.trans q) (point δ)).mono_left a)

#print axioms relate
#print axioms expose
end YMCS.Torus.WilsonLoop.Profile.Quadrature

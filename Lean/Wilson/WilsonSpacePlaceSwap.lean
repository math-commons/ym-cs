import WilsonSpacePlaceCoincide
/-!
# A single finite-lattice separation test controls every mixed probe
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset UniformSpace
open scoped Classical Topology ComplexConjugate ComplexOrder InnerProductSpace
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
open YMCS.Marked

open scoped ENNReal
variable {s t θ : ℝ} {p q S : ℕ} {v : ℤ → ℝ}

open Time
variable {N : ℕ → Shape} {b : ℕ → ℝ} {C : ∀ i, ℕ → Spatial (N i)}
    {k : ℕ} {W : ℕ → ℕ → ℝ → ℂ} (r : MatrixLimit N b k C θ W)

variable {x y : ℕ → ℤ} {a : ℕ}

variable (h : MixedData N b k C θ atTop)


include h

theorem read_swap_both (lt : θ < 1)
    (d : t ∈ Set.Ioo (0:ℝ) 1) (v : Near (span N) atTop x t)
    (z : Near (span N) atTop y (1/2))
    (m : Tendsto (fun i => sep N b k C p q i (y i)) atTop (𝓝 0))
    {a c : ℕ} (w : Tendsto (fun i => sep N b k C a c i (y i)) atTop (𝓝 0)) :
    Tendsto (fun i => mix N b k C p a i (x i) - mix N b k C q c i (x i)) atTop (𝓝 0) := by
  apply tendsto_of_subseq_tendsto
  intro f g
  obtain ⟨l,W,l₀,r⟩ := (h.pull g).select lt
  have u := g.comp l₀.tendsto_atTop
  have e : delta W p q (1/2) = 0 :=
    tendsto_nhds_unique (sep_limit r p q (by norm_num) (z.pull u)) (m.comp u)
  have e' : delta W a c (1/2) = 0 :=
    tendsto_nhds_unique (sep_limit r a c (by norm_num) (z.pull u)) (w.comp u)
  refine ⟨l,?_⟩
  have b := (r.samples p a _ d _ (v.pull u)).sub (r.samples q c _ d _ (v.pull u))
  rw [(replacement r e a d).1,(replacement r e' q d).2,sub_self] at b
  exact b

#print axioms read_swap_both
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction

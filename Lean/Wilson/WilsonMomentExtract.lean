import WilsonMomentRound
/-!
# Compactness first at the midpoint and then at any interior positive tilt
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

def Family (D : ∀ n, Atoms n) (s : ℕ → ℝ) := fun n => (D n).law (s n)

lemma heat_nonneg (μ : FiniteMeasure Band) (s : ℝ) : 0 ≤ heat μ s :=
  integral_nonneg fun x => Real.rpow_nonneg x.2.1 _

lemma obtain_mid (d : Grids G D) :
    ∃ (μ : FiniteMeasure Band) (f : Filter ℕ), NeBot f ∧ f ≤ atTop ∧
      Tendsto (Family D 0) f (𝓝 μ) ∧ heat μ 0 = G (1/2)-1 := by
  have p : 0 ≤ G (1/2)-1 := (heat_nonneg _ _).trans_eq (d.total 0)
  have h (n : ℕ) : heat (Family D 0 n) 0 = G (1/2)-1 := d.total _
  obtain ⟨μ,f,u,z,k⟩ := Time.Beam.extract (U:=Family D 0) (l:=atTop)
    p (Eventually.of_forall (fun n => (h n).le))
  refine ⟨μ,f,u,z,k,?_⟩
  exact tendsto_nhds_unique (heat_tendsto k le_rfl) (tendsto_const_nhds.congr (fun n => (h n).symm))

theorem obtain_tilt [NeBot f] (g : Interior θ G) (d : Grids G D) (a : f ≤ atTop)
    (p : 0 < δ) (q : δ < 1/2) :
    ∃ (ν : FiniteMeasure Band) (L : Filter ℕ), NeBot L ∧ L ≤ f ∧
      Tendsto (Family D (point δ)) L (𝓝 ν) := by
  let B := 2*(G (1/2-δ)-1)+1
  have c := (g.bounds _ (show 1/2-δ ∈ Set.Ioo (0:ℝ) 1 from ⟨by linarith,by linarith⟩)).1
  have k : 0 ≤ B := by unfold B; linarith only [c]
  refine Time.Beam.extract k ?_
  have r := displayed g d p.le q (point δ)
  have b : 2*(G (1/2-δ)-1) < B := lt_add_of_pos_right _ zero_lt_one
  filter_upwards [(r.eventually (gt_mem_nhds b)).filter_mono a] with n h
  rw [add_neg_cancel] at h
  exact (le_add_of_nonneg_left (heat_nonneg _ _)).trans h.le

#print axioms heat_nonneg
#print axioms obtain_mid
#print axioms obtain_tilt
end YMCS.Torus.WilsonLoop.Profile.Quadrature

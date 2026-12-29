import WilsonArrayTwoLaws
/-!
# Both directed families have a common quadrature and separately tight positive tilts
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
open ProbabilityTheory
variable {ε : ℝ}
variable {H : ℝ → ℝ} {z : ℂ}

variable {E : ∀ n, Atoms n} {α β : FiniteMeasure Band}


theorem Valid.sides (g : Valid G) :
    ∃ D E, Side D E (fun t => G (1/2+t)-1) ∧ Side E D (fun t => G (1/2-t)-1) := by
  choose A w using fun n => (good g.positive n).atomic
  refine ⟨fun n => (A n).left,fun n => (A n).right,?_,?_⟩
  · intro t p q s
    have k := g.continuous.continuousAt
      (isOpen_Ioo.mem_nhds (show 1/2+t ∈ Set.Ioo (0:ℝ) 1 from ⟨by linarith,by linarith⟩))
    refine ((k.tendsto.comp ((round_limit p).const_add (1/2))).sub_const 1).congr' ?_
    filter_upwards [inside p q] with n u
    exact (((A n).forward (s n) u).trans ((w n (n+rounds t n) (by omega)).trans
      (congrArg (fun z => G z - 1) (mesh_times u).1))).symm
  intro t p q s
  have k := g.continuous.continuousAt
    (isOpen_Ioo.mem_nhds (show 1/2-t ∈ Set.Ioo (0:ℝ) 1 from ⟨by linarith,by linarith⟩))
  refine ((k.tendsto.comp ((round_limit p).const_sub (1/2))).sub_const 1).congr' ?_
  filter_upwards [inside p q] with n u
  exact (((A n).backward (s n) u).trans ((w n (n-rounds t n) (by omega)).trans
    (congrArg (fun z => G z - 1) (mesh_times u).2))).symm

lemma Side.tight [NeBot f] (d : Side D E G) (a : f ≤ atTop)
    (p : 0 ≤ δ) (q : δ < 1/2) :
    ∃ (ν : FiniteMeasure Band) (L : Filter ℕ), NeBot L ∧ L ≤ f ∧
      Tendsto (Family E (point δ)) L (𝓝 ν) := by
  let B := |G δ| + 1
  have k : 0 ≤ B := by unfold B; positivity
  have u : G δ < B := (le_abs_self _).trans_lt (lt_add_of_pos_right _ zero_lt_one)
  refine Time.Beam.extract k ?_
  have r := d δ p q (point δ)
  filter_upwards [(r.eventually (gt_mem_nhds u)).filter_mono a] with n h
  rw [add_neg_cancel] at h
  exact (le_add_of_nonneg_left (heat_nonneg _ _)).trans h.le

lemma Side.mid [NeBot f] (d : Side D E G) (a : f ≤ atTop) :
    ∃ (ν : FiniteMeasure Band) (L : Filter ℕ), NeBot L ∧ L ≤ f ∧
      Tendsto (Family E 0) L (𝓝 ν) := by
  have e : point 0 = 0 := by ext n; simp [point,delta,rounds]
  simpa only [e] using d.tight a (δ:=0) le_rfl (by norm_num)

#print axioms Valid.sides
#print axioms Side.tight
#print axioms Side.mid
end YMCS.Torus.WilsonLoop.Profile.Quadrature

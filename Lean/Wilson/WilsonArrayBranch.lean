import WilsonArraySides
/-!
# Uniform exponential moments and absence of escaped high energies on either branch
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

variable [NeBot f] (d : Side D E G) (a : f ≤ atTop)
    (mD : Tendsto (Family D 0) f (𝓝 μ))
    (mE : Tendsto (Family E 0) f (𝓝 ν))


structure Branch (ν : FiniteMeasure Band) : Prop where
  positive : ∀ᵐ x ∂(ν:Measure Band), 0 < x.val
  moments (t : ℝ) : -(1/2) < t →
    Integrable (fun x : Band => x.val ^ t) (ν:Measure Band)

include d a mE

theorem Side.recover (p : 0 < δ) (q : δ < 1/2) :
    ∃ (α : FiniteMeasure Band) (L : Filter ℕ), NeBot L ∧ L ≤ f ∧
      Tendsto (Family E (point δ)) L (𝓝 α) ∧ ν = untilt p α := by
  obtain ⟨α,L,u,z,k⟩ := d.tight a p.le q
  refine ⟨α,L,u,z,k,?_⟩
  apply Time.Charge.Aux.heat_unique
  intro n
  exact (relate (z.trans a) (mE.mono_left z) k p (Nat.cast_nonneg n)).trans
    (undo_heat α p (add_pos_of_pos_of_nonneg p (Nat.cast_nonneg n))).symm

theorem Side.branch : Branch ν := by
  constructor
  · obtain ⟨α,_,_,_,_,e⟩ := d.recover a mE (δ:=1/4) (by norm_num) (by norm_num)
    rw [e]
    exact clear _ _
  intro t b
  obtain ⟨δ,y,z⟩ := exists_between (show max 0 (-t) < 1/2 from
    max_lt (by norm_num) (by linarith))
  obtain ⟨p,d'⟩ := max_lt_iff.mp y
  obtain ⟨α,_,_,_,_,e⟩ := d.recover a mE p z
  rw [e]
  exact integrable_untilt α p (by linarith)

#print axioms Branch
#print axioms Side.recover
#print axioms Side.branch
end YMCS.Torus.WilsonLoop.Profile.Quadrature

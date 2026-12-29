import WilsonArrayBranch
/-!
# The unequal-sign tilt recovers each directed entry at every real interior offset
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


include d a mD mE in
theorem Side.view (p : 0 ≤ t) (q : t < 1/2) :
    heat μ t + heat ν (-t) = G t := by
  rcases p.eq_or_lt with u|u
  · subst t
    have r := (d 0 le_rfl q 0).mono_left a
    have y := (heat_tendsto mD (t:=0) le_rfl).add (heat_tendsto mE (t:=0) le_rfl)
    rw [neg_zero]
    apply tendsto_nhds_unique y
    simpa only [Family,point,delta,rounds,zero_mul,Nat.floor_zero,Nat.cast_zero,zero_div,
      Pi.zero_apply,neg_zero,add_zero] using r
  obtain ⟨δ,b,c⟩ := exists_between q
  have e := u.trans b
  obtain ⟨α,L,h,z,k,f₀⟩ := d.recover a mE e c
  have r := round_limit u.le
  have u₀ := moving u (mD.mono_left z) (r.mono_left (z.trans a))
  have v := (round_limit e.le).add r.neg
  have u₁ := moving (show 0 < δ + -t by linarith) k (v.mono_left (z.trans a))
  rw [f₀,undo_heat α e (t:=-t) (by linarith)]
  refine tendsto_nhds_unique (u₀.add u₁) (((d t u.le q (point δ)).mono_left (z.trans a)).congr ?_)
  intro n
  exact congrArg (· + heat ((E n).law (point δ n)) (point δ n + -point t n))
    ((D n).shift_law _ _)

#print axioms Side.view
end YMCS.Torus.WilsonLoop.Profile.Quadrature

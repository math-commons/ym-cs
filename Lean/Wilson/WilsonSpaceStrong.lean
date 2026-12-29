import WilsonSpaceState
/-!
# Strongly continuous unitary real-time evolution of mixed centered Wilson insertions
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset UniformSpace
open scoped Classical Topology ComplexConjugate ComplexOrder InnerProductSpace
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
open YMCS.Marked
variable {W : ℕ → ℕ → ℝ → ℂ}
  {g : JointPositive W} {c : ∀ i j, ContinuousOn (W i j) (Set.Ioo 0 1)}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {φ : Point → E} (u : Represents W g c φ)

variable [CompleteSpace E]


lemma move_zone (z : ℂ) (h : z ∈ zone) (t : ℝ) : z+t*Complex.I ∈ zone := by
  simpa [zone] using h

namespace Represents

theorem evolve_state (p : ℕ) {z : ℂ} (h : z ∈ zone) (t : ℝ) :
    u.evolution t (state φ p z) = state φ p (z+t*Complex.I) := by
  rw [evolve,state_value _ h,acts,state_value _ (move_zone _ h _)]
  rfl

theorem evolves_add (s t : ℝ) (x : E) :
    u.evolution (s+t) x = u.evolution s (u.evolution t x) := by
  rw [evolve,compose]
  rfl

theorem evolves_zero (x : E) : u.evolution 0 x = x := by
  rw [evolve,identity]
  rfl

theorem orbit (x : Point) : Continuous (fun t => u.evolution t (φ x)) := by
  have h (t : ℝ) : u.evolution t (φ x) = state φ x.1 (x.2.val + t*Complex.I) := by
    rw [evolve,acts,state_value _ (move_zone _ x.2.2 _)]
    rfl
  simp_rw [h]
  rw [continuous_iff_continuousAt]
  intro t
  have q : ContinuousAt (fun a : ℝ => x.2.val + a*Complex.I) t := by fun_prop
  exact (u.continuous_state x.1 (move_zone _ x.2.2 t)).comp
    (f:=fun a : ℝ => x.2.val + a*Complex.I) q

theorem on_span {x : E} (h : x ∈ Submodule.span ℂ (Set.range φ)) :
    Continuous (fun t => u.evolution t x) := by
  induction h using Submodule.span_induction with
  | mem y hy => obtain ⟨w,rfl⟩ := hy; exact u.orbit w
  | zero => simp only [map_zero]; exact continuous_const
  | add a b _ _ ha hb => simp_rw [map_add]; exact ha.add hb
  | smul α x _ hx => simp_rw [map_smul]; exact continuous_const.smul hx

theorem strong (x : E) : Continuous (fun t => u.evolution t x) := by
  obtain ⟨y,b,d⟩ := mem_closure_iff_seq_limit.mp (u.total x)
  have e : TendstoUniformly (fun n t => u.evolution t (y n)) (fun t => u.evolution t x) atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε h
    filter_upwards [Metric.tendsto_nhds.mp d _ h] with i w
    intro t
    rw [(u.evolution t).isometry.dist_eq,dist_comm]
    exact w
  exact e.continuous (.of_forall (fun i => u.on_span (b i)))

end Represents

#print axioms Represents.evolve_state
#print axioms Represents.evolves_add
#print axioms Represents.evolves_zero
#print axioms Represents.orbit
#print axioms Represents.strong
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction

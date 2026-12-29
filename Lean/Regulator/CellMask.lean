import CellMean
set_option autoImplicit false
open MeasureTheory Finset Matrix
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus
noncomputable section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {K L : X → X → ℂ}

namespace Bridge
open scoped ComplexOrder MatrixOrder
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]

namespace Strip
open WilsonSlice TimeCycle
variable {X G : Type} [TopologicalSpace X] [TopologicalSpace G]
  [Group G] [MeasurableSpace G] {ν : Measure G} {m n : ℕ}
  (W : Open X G J ν)


open scoped Matrix.Norms.Operator
attribute [local instance] mENorm

structure Mask (A : Type) [MeasurableSpace A] where
  f : A → ℝ
  meas : Measurable f
  pos : ∀ a, 0 ≤ f a
  hi : ∀ a, f a ≤ 1

namespace Mask
variable {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
def empty : Mask A := ⟨fun _ => 1,measurable_const,fun _ => zero_le_one,fun _ => le_rfl⟩

def pull (f : Mask A) {p : B → A} (h : Measurable p) : Mask B :=
  ⟨fun b => f.f (p b),f.meas.comp h,fun _ => f.pos _,fun _ => f.hi _⟩

def mul (f g : Mask A) : Mask A :=
  ⟨fun a => f.f a * g.f a,f.meas.mul g.meas,fun a => mul_nonneg (f.pos a) (g.pos a),
   fun a => mul_le_one₀ (f.hi a) (g.pos a) (g.hi a)⟩

variable [TopologicalSpace A] [CompactSpace A] [BorelSpace A]
  {μ : Measure A} [IsFiniteMeasure μ]
lemma int (f : Mask A) {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
    {H : A → T} (c : Continuous H) :
    Integrable (fun a => f.f a • H a) μ :=
  (c.integrable_of_hasCompactSupport (.of_compactSpace _)).bdd_smul 1
    f.meas.aestronglyMeasurable (Filter.Eventually.of_forall fun a => by
      rw [Real.norm_of_nonneg (f.pos _)]
      exact f.hi _)
end Mask

structure Gate (I : Type) [Fintype I] where
  Q : X → Matrix I J ℂ
  cont : Continuous Q
  eqn : ∀ y x i j, ((Q y)ᴴ * Q x) i j = ∫ g, W.P y x g i j ∂ν

theorem choose_gate : ∃ (I : Type) (_ : Fintype I), Nonempty (Gate W I) := by
  obtain ⟨I,i,Q,p,h⟩ := W.cut
  exact ⟨I,i,⟨Q,continuous_matrix p,h⟩⟩

end Strip

end Bridge

end
end YMCS.Torus

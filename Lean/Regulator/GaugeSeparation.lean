import GaugeAvoid
set_option autoImplicit false
open Finset Filter Matrix
open scoped Topology Classical Matrix.Norms.L2Operator
namespace YMCS.Torus.GaugeCover
noncomputable section
open Vacuum Vacuum.Forest Vacuum.Slice Vacuum.Slice.Continuation
variable {M : Shape} {k h n : ℕ} {I J : Type} {s t u r δ ε : ℝ}

/-- A compact family of local problems with a freely chosen
direction. No continuity of the choices is required. -/
theorem uniform_positive {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y] [FirstCountableTopology X] [FirstCountableTopology Y]
    (f : Z → X → Y → ℝ) (a : ∀ z, Continuous (Function.uncurry (f z)))
    (b : ∀ x, ∃ z, ∀ y, 0 < f z x y) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x, ∃ z, ∀ y, ε ≤ f z x y := by
  by_contra! bad
  choose x h using fun n : ℕ => bad (1/(n+1:ℝ)) (by positivity)
  obtain ⟨u,_,φ,m,w⟩ := isCompact_univ.tendsto_subseq (x := x) fun _ => Set.mem_univ _
  obtain ⟨z,v⟩ := b u
  choose y k using fun n => h (φ n) z
  obtain ⟨p,_,ψ,j,q⟩ := isCompact_univ.tendsto_subseq (x := y) fun _ => Set.mem_univ _
  have t := (a z).continuousAt.tendsto.comp
    ((w.comp j.tendsto_atTop).prodMk_nhds q)
  have s₀ : Tendsto (fun n : ℕ => (1:ℝ)/(n+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have s := (s₀.comp m.tendsto_atTop).comp j.tendsto_atTop
  exact (v p).not_ge (le_of_tendsto_of_tendsto' t s (fun n => (k (ψ n)).le))

/-- The four quaternionic directions are chosen one at a time.
I enumerates possible lists of old frames on the new patch. -/
theorem separated (I : Type) [Fintype I] [Nonempty I] (n : k < 4) (d : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ A : I → Fin k → SU, ∃ g : SU,
      ∀ (j : I) (a : Fin k → ℝ) (b : ℝ), (∀ i, a i ∈ Set.Icc (0:ℝ) 1) →
        b ∈ Set.Icc δ 1 → ε ≤ ‖lin (A j) a + b • g.val‖ := by
  letI : TopologicalSpace I := ⊥
  letI : DiscreteTopology I := ⟨rfl⟩
  let Y := I × (Fin k → Set.Icc (0:ℝ) 1) × Set.Icc δ 1
  let f (g : SU) (A : I → Fin k → SU) (y : Y) :=
    ‖lin (A y.1) (fun i => (y.2.1 i).val) + y.2.2.val • g.val‖
  have c (g : SU) : Continuous (Function.uncurry (f g)) := by
    unfold Function.uncurry f lin
    have e : Continuous (fun p : (I → Fin k → SU) × Y => p.1 p.2.1) :=
      (show Continuous (fun q : I × (I → Fin k → SU) => q.2 q.1) from
        continuous_prod_of_discrete_left.mpr (fun i => continuous_apply i)).comp
          (continuous_snd.fst.prodMk continuous_fst)
    dsimp [Y] at e ⊢
    fun_prop
  have t (A : I → Fin k → SU) : ∃ g : SU, ∀ y, 0 < f g A y := by
    obtain ⟨g,h⟩ := avoid n A
    exact ⟨g,fun y => norm_pos_iff.mpr (h _ _ _ (d.trans_le y.2.2.property.1).ne')⟩
  obtain ⟨ε,p,h⟩ := uniform_positive f c t
  refine ⟨ε,p,fun A => ?_⟩
  obtain ⟨g,u⟩ := h A
  exact ⟨g,fun i a b t h => u (i,(fun j => ⟨a j,t j⟩),⟨b,h⟩)⟩

end
end YMCS.Torus.GaugeCover

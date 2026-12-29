import FreeCoordinates

open Filter Topology Finset
namespace YMCS.FiniteMin
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Quantification over all first-order curves also tests an entire
neighborhood. No uniform rate of convergence over curves is assumed. -/
theorem neighborhood {P : E → Prop}
    (h : ∀ (g : ℝ → E) w, g 0 = 0 → HasDerivAt g w 0 → ∀ᶠ t in 𝓝 0, P (g t)) :
    ∀ᶠ y in 𝓝 0, P y := by
  have z : P 0 := (h (fun _ => 0) 0 rfl (hasDerivAt_const _ _)).self_of_nhds
  by_contra bad
  obtain ⟨x,hx,k⟩ := exists_seq_forall_of_frequently (not_eventually.mp bad)
  have ne (n) : x n ≠ 0 := fun e => k n (e.symm ▸ z)
  obtain ⟨w,φ,_,hp,hw⟩ := directions ne
  have ht := (hx.comp hp).norm
  rw [norm_zero] at ht
  obtain ⟨g,σ,gz,d,_,_,e⟩ := graph _ ht (fun n => norm_ne_zero_iff.mpr (ne _))
    (x ∘ φ) w hw
  obtain ⟨n,hn⟩ := (ht.eventually (h g w gz d)).exists
  rw [e n] at hn
  exact k _ hn

end
end YMCS.FiniteMin

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

lemma filled_jet {g : ℝ → Space2 l M} {w : Space2 l M} (z : g 0 = 0) (h : HasDerivAt g w 0) :
    atIdentity (fun t => rawPoint (g t)) (vel (fill w)) := by
  apply lift_jet (x := fill ∘ g) (by rw [Function.comp_apply,z,fill_zero])
  rw [hasDerivAt_iff_tendsto_slope_zero] at h ⊢
  have u := (regular_fill w).continuousAt.tendsto.comp h
  simp only [Function.comp_def,z,fill_zero,sub_zero,fill_scale] at u ⊢
  exact u

variable {β τ : ℝ} {A : Field (fine l M) → ℝ}
    (B : Branch l M β τ A)

lemma center_one : B.center 1 = 1 := by
  obtain ⟨_,h⟩ := B.smooth _ _ (const_jet _)
  exact zero_of_jet h

theorem center_test {P : Field M → Field (fine l M) → Prop}
    (h : ∀ V v, atIdentity V v → ∀ᶠ t in 𝓝 0, P (V t) (B.center (V t))) :
    ∀ᶠ V in 𝓝 1, P V (B.center V) := by
  have k : ∀ᶠ x in 𝓝 (0:Space M), P (lift x) (B.center (lift x)) :=
    FiniteMin.neighborhood fun _ _ z d => h _ _ (lift_jet z d)
  filter_upwards [cont_coord.eventually k,recover_near] with V hv e
  rwa [e] at hv

lemma center_tends : Tendsto B.center (𝓝 1) (𝓝 1) := by
  refine tendsto_iff_forall_eventually_mem.mpr fun s hs => center_test B (P := fun _ U => U ∈ s) ?_
  intro V v hv
  obtain ⟨_,h⟩ := B.smooth V v hv
  exact (identity_limit h).eventually hs

lemma center_tree : ∀ᶠ V in 𝓝 1, OnTree l M (B.center V) :=
  center_test B (P := fun _ => OnTree l M) B.tree

def testCost (l : ℕ+) (M : Shape) (β τ : ℝ) (A : Field (fine l M) → ℝ)
    (p : Space M × Space2 l M) := charge l M β τ A (lift p.1) (rawPoint p.2)

theorem joint_test : ∀ᶠ p in 𝓝 (0:Space M × Space2 l M),
    B.output (lift p.1) ≤ testCost l M β τ A p := by
  refine FiniteMin.neighborhood ?_
  intro g w z d
  have hv := lift_jet (x := fun t => (g t).1) (by simp [z]) d.fst
  have hu := filled_jet (g := fun t => (g t).2) (by simp [z]) d.snd
  exact B.compare _ _ hv _ _ hu (fun _ => raw_tree_point _)

end
end YMCS.Torus.Vacuum.Slice

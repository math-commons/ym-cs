import TorusStressForce
/-! A mean value selector used only on the limiting scalar trace. Equal arguments are allowed. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Stress
open Torus Torus.Rigid Torus.ObservationGrid Torus.ShortTrace
open Stencil Replicas
variable {L : Period} {P : Period → ℝ} {k : ℤ}
variable {D : Five.Box} {t x y z u v a b : ℝ}
variable {ι : Type*} {l : Filter ι} {f g : ℝ → ℝ}

variable {T X Y U : ι → ℝ}
variable {β : ℝ} {q : Mesh 1}

lemma between_force (h : Five.Trace D) (p : 0 < t) (r : 0 < x) (s : 0 < y) (e : t < u) :
    ∃ c ∈ Set.Icc t u, D u x y - D t x y = (u-t) * force D c x y := by
  have a : ContinuousOn (fun b => D b x y) (Set.Icc t u) :=
    fun b i => (force_at h (p.trans_le i.1) r s).continuousAt.continuousWithinAt
  obtain ⟨c,j,v⟩ := exists_hasDerivAt_eq_slope (fun b => D b x y)
    (fun b => force D b x y) e a (fun _ i => force_at h (p.trans i.1) r s)
  refine ⟨c,Set.Ioo_subset_Icc_self j,?_⟩
  rw [v,mul_div_cancel₀ _ (sub_ne_zero.mpr e.ne')]

theorem bridge_exists (h : Five.Trace D) (t u x y : ℝ) :
    ∃ c ∈ Set.uIcc t u, 0 < t → 0 < u → 0 < x → 0 < y →
      D u x y - D t x y = (u-t)*force D c x y := by
  by_cases p : 0 < t ∧ 0 < u ∧ 0 < x ∧ 0 < y
  · obtain ⟨a,b,r,s⟩ := p
    rcases lt_trichotomy t u with e|e|e
    · obtain ⟨c,j,q⟩ := between_force h a r s e
      exact ⟨c,by rwa [Set.uIcc_of_le e.le],fun _ _ _ _ => q⟩
    · subst u
      exact ⟨t,Set.left_mem_uIcc,by simp⟩
    obtain ⟨c,j,q⟩ := between_force h b r s e
    exact ⟨c,by rwa [Set.uIcc_of_ge e.le],fun _ _ _ _ => by linear_combination -q⟩
  exact ⟨t,Set.left_mem_uIcc,fun a b r s => (p ⟨a,b,r,s⟩).elim⟩

def bridge (h : Five.Trace D) (t u x y : ℝ) := (bridge_exists h t u x y).choose

lemma bridge_limit (h : Five.Trace D) (a : Tendsto T l (𝓝 t)) (b : Tendsto U l (𝓝 t))
    (X Y : ι → ℝ) :
    Tendsto (fun i => bridge h (T i) (U i) (X i) (Y i)) l (𝓝 t) := by
  have w (i : ι) := (bridge_exists h (T i) (U i) (X i) (Y i)).choose_spec.1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa using a.min b) (by simpa using a.max b) (fun i => (w i).1) (fun i => (w i).2)

end YMCS.Marked.Stress
end

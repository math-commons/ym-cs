import IsolatedPatch
open Matrix Filter Finset
open scoped Topology ComplexConjugate
namespace YMCS.Torus.Vacuum
open Prediction
noncomputable section
variable {M : Shape} {l : ℕ+}

variable {β τ : ℝ} {C : Schur.Cov (Cells.fine l M)}
  {A : Field (Cells.fine l M) → ℝ}


/-- On any fixed finite grid and after any finite quadratic history,
obtain a compact tree minimizer with the required first variations.
The patch is fixed before the output field is varied. -/
theorem block_exists (r : Schur.History (Cells.fine l M) β C) (ht : 0 < τ)
    (ha : expands A β C) (hz : A 1 = 0) (hc : Continuous A) :
    ∃ B : Branch l M β τ A, Continuous B.output ∧ B.output 1 = 0 ∧
      expands B.output (β/l.val) (Schur.step l M τ C) := by
  obtain ⟨m,hm,z,t,c,h⟩ := chosen r ht ha hz hc
  have d (V : ℝ → Field M) (v : Tangent M) (hv : atIdentity V v) :
      ∃ u, atIdentity (fun s => lift (m (V s))) u := by
    obtain ⟨U,u,hu,hT,e⟩ := comparison_curve r ht v
    have mz : (m ∘ V) 0 = 0 := by rw [Function.comp_apply,zero_of_jet hv,z]
    have mt : Tendsto (m ∘ V) (𝓝 0) (𝓝 0) := t.comp (identity_limit hv)
    have best := h U u hu hT
    refine ⟨_,lift_jet mz (FiniteMin.derivative mz mt (axes (components u)) ?_ ?_)⟩
    · intro a s w at0 st0 ns hi hx
      exact vertical r ht ha hz hv hu st0 ns hi hx
        (Eventually.of_forall fun _ => hm _) ((at0.eventually best).mono fun n hn => hn _)
    · intro a w at0 ne hw
      have one : Tendsto (fun n => (a n)⁻¹ * a n) atTop (𝓝 1) :=
        tendsto_const_nhds.congr fun n => (inv_mul_cancel₀ (ne n)).symm
      obtain ⟨sl,cmp⟩ := test hv hu ha at0 ne one hw
        (Eventually.of_forall fun _ => hm _) ((at0.eventually best).mono fun n hn => hn _)
      rw [one_smul,one_smul] at cmp
      exact velocities (joint_unique r ht sl (tree_tangent hu (Eventually.of_forall hT)) cmp e)
  let B : Branch l M β τ A :=
    { center := fun V => lift (m V)
      smooth := d
      tree := fun _ _ _ => Eventually.of_forall fun _ => hm _
      compare := fun V _ _ U u hu hT => (h U u hu hT).mono fun s hs => hs (V s) }
  refine ⟨B,c,?_,B.expansion r ht ha⟩
  change charge l M β τ A 1 (lift (m 1)) = _
  rw [z,lift_zero,charge_one,hz]

/-- Actual local compact minimizations of Wilson action. Retain
continuity of the output on the full grid, using the same compact
patch for every output. No global minimum principle outside it. -/
inductive Tower : (M : Shape) → ℝ → Schur.Cov M → (Field M → ℝ) → Prop where
  | bare (M : Shape) {β : ℝ} (hb : 0 < β) :
      Tower M β (Schur.wilson M) (fun U => β * energy U)
  | step {l : ℕ+} {M : Shape} {β τ : ℝ} {C : Schur.Cov (Cells.fine l M)}
      {A : Field (Cells.fine l M) → ℝ}
      (before : Tower (Cells.fine l M) β C A) (ht : 0 < τ)
      (B : Branch l M β τ A) (hc : Continuous B.output) :
      Tower M (β/l.val) (Schur.step l M τ C) B.output

theorem tower_properties {D : Schur.Cov M} {F : Field M → ℝ} (h : Tower M β D F) :
    Schur.History M β D ∧ Continuous F ∧ F 1 = 0 ∧ expands F β D := by
  induction h with
  | bare M hb =>
    exact ⟨.start M hb,continuous_const.mul energy_continuous,by simp [energy,face],
      bare_expands hb _⟩
  | step _ ht B hc ih =>
    obtain ⟨r,_,hz,ha⟩ := ih
    refine ⟨.advance r ht,hc,?_,B.expansion r ht ha⟩
    obtain ⟨u,hu⟩ := B.smooth _ _ (const_jet _)
    have he : B.center 1 = 1 := zero_of_jet hu
    rw [Branch.output,he,charge_one,hz]

theorem realizes {D : Schur.Cov M} (r : Schur.History M β D) :
    ∃ F : Field M → ℝ, Tower M β D F ∧ Continuous F ∧ F 1 = 0 ∧ expands F β D := by
  induction r with
  | start M hb =>
    have h := Tower.bare M hb
    exact ⟨_,h,(tower_properties h).2⟩
  | advance r ht ih =>
    obtain ⟨F,h,hc,hz,ha⟩ := ih
    obtain ⟨B,c,z,a⟩ := block_exists r ht ha hz hc
    exact ⟨_,.step h ht B c,c,z,a⟩

end
end YMCS.Torus.Vacuum

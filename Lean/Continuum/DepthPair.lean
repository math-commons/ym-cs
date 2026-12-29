import CriticalValue

/-! Two sequences converging to a common limit. Finite dimensionality
lets us test this relation on constant input vectors. -/
set_option autoImplicit false
open Filter Topology Finset
open scoped ContDiff Classical
noncomputable section
namespace YMCS.Variation.Depth
variable {E F G H : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {n p : ℕ}

def Joint {X : Type} [TopologicalSpace X] (x y : ℕ → X) :=
  ∃ a, Tendsto x atTop (𝓝 a) ∧ Tendsto y atTop (𝓝 a)

variable {X Y W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]
  {x y : ℕ → X} {u v : ℕ → Y}

lemma Joint.const (x : X) : Joint (fun _ => x) (fun _ => x) :=
  ⟨x,tendsto_const_nhds,tendsto_const_nhds⟩

lemma Joint.congr {r s : ℕ → X} (h : Joint x y) (a : ∀ i, x i = r i) (b : ∀ i, y i = s i) :
    Joint r s := (funext a) ▸ (funext b) ▸ h

lemma Joint.map (h : Joint x y) {f : X → Y} (e : Continuous f) :
    Joint (fun i => f (x i)) (fun i => f (y i)) := by
  obtain ⟨a,p,q⟩ := h
  exact ⟨_,(e.tendsto _).comp p,(e.tendsto _).comp q⟩

lemma Joint.prod (h : Joint x y) (b : Joint u v) :
    Joint (fun i => (x i,u i)) (fun i => (y i,v i)) := by
  obtain ⟨a,p,q⟩ := h
  obtain ⟨b,r,s⟩ := b
  exact ⟨_,p.prodMk_nhds r,q.prodMk_nhds s⟩

omit [NormedSpace ℝ E] in
lemma Joint.add {x y u v : ℕ → E} (h : Joint x y) (b : Joint u v) :
    Joint (fun i => x i + u i) (fun i => y i + v i) :=
  (h.prod b).map (continuous_fst.add continuous_snd)

omit [NormedSpace ℝ E] in
lemma Joint.sub {x y u v : ℕ → E} (h : Joint x y) (b : Joint u v) :
    Joint (fun i => x i - u i) (fun i => y i - v i) :=
  (h.prod b).map (continuous_fst.sub continuous_snd)

omit [NormedSpace ℝ E] in
lemma Joint.zero {x y : ℕ → E} (h : Joint x y) :
    Tendsto (fun i => x i - y i) atTop (𝓝 0) := by
  obtain ⟨a,p,q⟩ := h
  simpa using p.sub q

lemma Joint.apply {x y : ℕ → E →L[ℝ] F} {u v : ℕ → E} (h : Joint x y) (b : Joint u v) :
    Joint (fun i => x i (u i)) (fun i => y i (v i)) :=
  (h.prod b).map (continuous_fst.clm_apply continuous_snd)

lemma Joint.pi {A : Type} {x y : ℕ → A → X} (h : ∀ a, Joint (fun i => x i a) (fun i => y i a)) :
    Joint x y := by
  choose z p q using h
  exact ⟨z,tendsto_pi_nhds.mpr p,tendsto_pi_nhds.mpr q⟩

lemma Joint.reflect [FiniteDimensional ℝ E] [T2Space X] [AddCommGroup X]
    [Module ℝ X] [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]
    (f : E →ₗ[ℝ] X) (e : Function.Injective f) {x y : ℕ → E}
    (h : Joint (f ∘ x) (f ∘ y)) : Joint x y := by
  obtain ⟨a,u,v⟩ := h
  have t := LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr e)
  obtain ⟨b,rfl⟩ := t.isClosed_range.mem_of_tendsto u (Eventually.of_forall fun i => ⟨x i,rfl⟩)
  exact ⟨_,t.tendsto_nhds_iff.mpr u,t.tendsto_nhds_iff.mpr v⟩

lemma Joint.clm [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {x y : ℕ → E →L[ℝ] F}
    (h : ∀ a, Joint (fun i => x i a) (fun i => y i a)) : Joint x y := by
  let f : (E →L[ℝ] F) →ₗ[ℝ] E → F := ⟨⟨fun L => ⇑L,fun _ _ => rfl⟩,fun _ _ => rfl⟩
  exact Joint.reflect f (fun _ _ e => ContinuousLinearMap.ext (congrFun e)) (Joint.pi h)

abbrev Multi (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (n : ℕ) :=
  ContinuousMultilinearMap ℝ (fun _ : Fin n => E) F

lemma multi_finite [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] :
    FiniteDimensional ℝ (Multi E F n) := by
  induction n generalizing F with
  | zero =>
    let f := continuousMultilinearCurryFin0 ℝ E F
    exact FiniteDimensional.of_injective f.toLinearEquiv.toLinearMap f.injective
  | succ n ih =>
    letI := ih (F := E →L[ℝ] F)
    let f := continuousMultilinearCurryRightEquiv' ℝ n E F
    exact FiniteDimensional.of_injective f.toLinearEquiv.toLinearMap f.injective

lemma Joint.multi [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {x y : ℕ → Multi E F n}
    (h : ∀ a, Joint (fun i => x i a) (fun i => y i a)) : Joint x y := by
  letI := multi_finite (E := E) (F := F) (n := n)
  let f : Multi E F n →ₗ[ℝ] (Fin n → E) → F := ⟨⟨fun L => ⇑L,fun _ _ => rfl⟩,fun _ _ => rfl⟩
  exact Joint.reflect f (fun _ _ e => ContinuousMultilinearMap.ext (congrFun e)) (Joint.pi h)

lemma Joint.eval {x y : ℕ → Multi E F n} {u v : ℕ → Fin n → E}
    (h : Joint x y) (b : Joint u v) : Joint (fun i => x i (u i)) (fun i => y i (v i)) := by
  exact (h.prod b).map (show Continuous (fun z : Multi E F n × (Fin n → E) => z.1 z.2) by fun_prop)

end YMCS.Variation.Depth
end

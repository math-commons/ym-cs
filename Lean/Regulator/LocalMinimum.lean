import Secants
open Filter Topology
namespace YMCS.FiniteMin
noncomputable section
open scoped Classical
variable {E : Type*} [NormedAddCommGroup E]


variable {Y : Type*} [TopologicalSpace Y]

/-- A compact minimization patch supports a continuous minimum, even
if the minimizing point is multivalued. -/
theorem value_continuous {K : Set E} (hk : IsCompact K) (f : Y → E → ℝ)
    (hc : ∀ x ∈ K, ∀ y, ContinuousAt (Function.uncurry f) (y,x))
    (m : Y → E) (hm : ∀ y, m y ∈ K) (hmin : ∀ y, IsMinOn (f y) K (m y)) :
    Continuous fun y => f y (m y) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hk
  let F (y : Y) (x : K) := f y x
  have hh : Continuous (Function.uncurry F) := by
    refine continuous_iff_continuousAt.mpr fun ⟨y,x⟩ => ?_
    have ht : Tendsto (fun p : Y × K => (p.1,p.2.val)) (𝓝 (y,x)) (𝓝 (y,x.val)) :=
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).tendsto (y,x)
    exact (hc x x.property y).tendsto.comp ht
  refine (isCompact_univ.continuous_sInf (f := F) hh).congr fun y => ?_
  apply IsLeast.csInf_eq
  refine ⟨⟨⟨m y,hm y⟩,Set.mem_univ _,rfl⟩,?_⟩
  rintro _ ⟨x,_,rfl⟩
  exact hmin y x.property

variable [FirstCountableTopology Y]

/-- Compactness forces every choice to converge to the isolated
minimizer. Only uniqueness at the base point is used. -/
theorem choice_limit {K : Set E} (hk : IsCompact K) (f : Y → E → ℝ)
    (hc : ∀ x ∈ K, ∀ y, ContinuousAt (Function.uncurry f) (y,x))
    (y₀ : Y) (hz : (0:E) ∈ K)
    (h0 : ∀ x ∈ K, f y₀ x ≤ f y₀ 0 → x = 0)
    (m : Y → E) (hm : ∀ y, m y ∈ K) (hmin : ∀ y, IsMinOn (f y) K (m y)) :
    Tendsto m (𝓝 y₀) (𝓝 0) := by
  apply tendsto_iff_forall_eventually_mem.mpr
  intro U hU
  by_contra fail
  obtain ⟨y,hy,bad⟩ := exists_seq_forall_of_frequently (not_eventually.mp fail)
  obtain ⟨x,hx,φ,hφ,h⟩ := hk.tendsto_subseq (x := m ∘ y) (fun n => hm _)
  have ht := hy.comp hφ.tendsto_atTop
  have hu := (hc x hx y₀).tendsto.comp (ht.prodMk_nhds h)
  have hv := (hc 0 hz y₀).tendsto.comp
    (ht.prodMk_nhds (tendsto_const_nhds (x := (0:E))))
  have e := h0 x hx (le_of_tendsto_of_tendsto hu hv
    (Eventually.of_forall fun n => hmin (y (φ n)) hz))
  rw [e] at h
  obtain ⟨n,hn⟩ := (h.eventually hU).exists
  exact bad (φ n) hn

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem local_choice {T : Set E} (hT : IsClosed T) (h0 : (0:E) ∈ T)
    (f : Y → E → ℝ) (y₀ : Y)
    (hc : ∀ᶠ x in 𝓝 (0:E), ∀ y, ContinuousAt (Function.uncurry f) (y,x))
    (hz : ∀ᶠ x in 𝓝 (0:E), x ∈ T → f y₀ x ≤ f y₀ 0 → x = 0) :
    ∃ m : Y → E, (∀ y, m y ∈ T) ∧ m y₀ = 0 ∧ Tendsto m (𝓝 y₀) (𝓝 0) ∧
      Continuous (fun y => f y (m y)) ∧
      ∀ᶠ x in 𝓝 (0:E), x ∈ T → ∀ y, f y (m y) ≤ f y x := by
  obtain ⟨r,hr,her⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hc.and hz)
  let K := Metric.closedBall (0:E) r ∩ T
  have hk : IsCompact K := (isCompact_closedBall _ _).inter_right hT
  have he : (0:E) ∈ K := ⟨Metric.mem_closedBall_self hr.le,h0⟩
  have pc (x) (hx : x ∈ K) := (her hx.1).1
  have pu (x) (hx : x ∈ K) := (her hx.1).2 hx.2
  have cf (y) : ContinuousOn (f y) K := by
    intro x hx
    exact ((pc x hx y).comp (f := fun z => (y,z))
      (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
  choose m hm mm using fun y => hk.exists_isMinOn ⟨0,he⟩ (cf y)
  refine ⟨m,fun y => (hm y).2,pu _ (hm y₀) (mm _ he),
    choice_limit hk f pc y₀ he pu m hm mm,value_continuous hk f pc m hm mm,?_⟩
  filter_upwards [Metric.closedBall_mem_nhds (0:E) hr] with x hx htx y using mm y ⟨hx,htx⟩

end
end YMCS.FiniteMin

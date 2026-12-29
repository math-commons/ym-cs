import DepthPartition
import UniformThermal
import CellStrict

/-! Public consequences for physical meshes. The first theorem spells out the
filter and the counterterm directly in terms of the finite partition Z. -/
set_option autoImplicit false
open Filter
open scoped Topology
namespace YMCS.Descent
open Torus Torus.ObservationGrid Torus.ShortTrace

variable {g R : ℝ}

theorem mesh_limit (k : ℤ) (hR : 0 < R) (hg : 0 < g) :
    ∃ F : Period → ℂ, ContinuousOn F {L | ∀ i, 0 < L i} ∧
      ∀ L : Period, (∀ i, 0 < L i) →
        (F L).im = 0 ∧ 0 < (F L).re ∧
        let u := Filter.comap (fun r : Mesh R =>
          (r.a, fun i => r.a * (r.sides i).val)) (𝓝 ((0:ℝ), L))
        u.NeBot ∧ Tendsto (fun r : Mesh R =>
          let β := 4 / (r.a * g)
          let p := Real.log (Z (cube r.ref) β k).re / (r.a * r.ref.val)^3
          (Real.exp (-(p * ∏ i, r.a * (r.sides i).val)) : ℂ) * Z r.sides β k)
          u (𝓝 (F L)) := by
  obtain ⟨F,h,v⟩ := unmarked k hR hg
  exact ⟨F,h.1,fun L e => ⟨(v L e).1,(v L e).2,h.2 L e⟩⟩

/-- Uniqueness on positive periods and one tolerance for all targets in a compact set. -/
theorem compact_limit (k : ℤ) (hR : 0 < R) (hg : 0 < g) :
    ∃ F, Returns (thermalNode (R := R)) (partition g k) sizes F ∧
      (∀ G, Returns (thermalNode (R := R)) (partition g k) sizes G → Set.EqOn F G sizes) ∧
      ∀ K : Set Period, IsCompact K → K ⊆ sizes → ∀ ε : ℝ, 0 < ε →
        ∃ d > 0, ∀ L ∈ K, ∀ r : Mesh R, dist (r.a, lengths r) ((0:ℝ),L) < d →
          dist (partition g k r) (F L) < ε := by
  obtain ⟨F,h,_⟩ := unmarked k hR hg
  exact ⟨F,h,fun _ u => Torus.unique_on _ _ _ h u,
    fun _ t v _ e => Torus.nearby _ _ _ h t v e⟩

/-- A single canonical excess profile gives all reference choices and heat lists. -/
theorem common_profile (k : ℤ) (hg : 0 < g) :
    ∃ f, Candidate g k f ∧ TrueLimit g k f ∧
      (∀ h, Candidate g k h → Set.EqOn f h sizes) ∧
      (∀ R : ℝ, 0 < R → ∀ F, Returns (thermalNode (R := R)) (partition g k) sizes F →
        ∀ L ∈ sizes, (change f R L : ℂ) = F L) ∧
      ∀ (s x y : ℝ), 0 < x → 0 < y →
        ∃! X, HeatList (fun t => slide f s (cell t x y)) X := by
  have a := canonical_profiles k
  obtain ⟨f,v⟩ := a.has hg
  have u := PartitionLimit.unique (partition_limit k) hg
  exact ⟨f,v,u.true_limit a hg v,fun h w => u f h v w,
    fun _ p _ r _ l => v.compare hg p r l,
    fun s _ _ d e => ((v.traced hg).slide_by s).list d e⟩

/-- The remaining part of this particular torus definition consists of its marked limits. -/
theorem fixed_iff_fields (k : ℤ) (hR : 0 < R) (hg : 0 < g) :
    FixedTorusLimit g k R ↔
    ∀ n (p : Fin n → Label), ∃ S,
      Returns (fieldNode (R := R)) (reading g k p) (separated n) S :=
  ⟨fun h => h.2.2, fun v => ⟨positive_trace k,unmarked k hR hg,v⟩⟩

end YMCS.Descent

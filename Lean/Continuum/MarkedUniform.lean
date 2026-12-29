import MarkedTransport

/-! Compact uniformity for moving data without any uniformity in the integer level. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology
namespace YMCS.Marked
open Torus
variable {n : ℕ} {R S g h c : ℝ} {k : ℤ}

abbrev Data (n : ℕ) := ℝ × ℝ × Samples n

def admissible (n : ℕ) : Set (Data n) :=
  {d | 0 < d.1 ∧ 0 < d.2.1 ∧ d.2.2 ∈ separated n}

structure Test (n : ℕ) where
  coupling : ℝ
  pos : 0 < coupling
  reference : ℝ
  obs : Observation reference n

def node (t : Test n) : ℝ × Data n :=
  (t.obs.grid.a,t.coupling,t.reference,sample t.obs)

def result (k : ℤ) (p : Fin n → Label) (t : Test n) :=
  reading t.coupling k p t.obs

def jointValue (F : Values) (h : ℝ) (p : Fin n → Label) (d : Data n) :=
  transport F (d.1/h) d.2.1 p d.2.2

lemma node_live {d : Data n} (hd : d ∈ admissible n) : (approach node d).NeBot := by
  let put := fun o : Observation d.2.1 n => Test.mk d.1 hd.1 d.2.1 o
  let A := approach (fieldNode (R := d.2.1)) d.2.2
  letI : A.NeBot := field_samples hd.2.1 _ hd.2.2
  have t : Tendsto fieldNode A (𝓝 (0,d.2.2)) := tendsto_comap
  have e : Tendsto put A (approach node d) := by
    apply tendsto_comap_iff.mpr
    exact t.fst_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds
      (tendsto_const_nhds.prodMk_nhds t.snd_nhds))
  exact e.neBot

theorem joint_fields {F : Values} (v : Realizes h k S F) (hh : 0 < h) (hS : 0 < S)
    (p : Fin n → Label) :
    Returns node (result k p) (admissible n) (jointValue F h p) ∧
    ∀ K : Set (Data n), IsCompact K → K ⊆ admissible n → ∀ ε : ℝ, 0 < ε →
      ∃ δ > 0, ∀ d ∈ K, ∀ w : Test n, dist (node w) ((0:ℝ),d) < δ →
        dist (result k p w) (jointValue F h p d) < ε := by
  have a (d : Data n) (hd : d ∈ admissible n) :
      (approach node d).NeBot ∧
        Tendsto (result k p) (approach node d) (𝓝 (jointValue F h p d)) := by
    have t : Tendsto node (approach node d) (𝓝 (0,d)) := tendsto_comap
    have q := t.snd_nhds
    exact ⟨node_live hd,
      moving_fields (G := Test.coupling) (D := Test.reference) v hh hS hd.1 hd.2.1 hd.2.2
        p Test.pos Test.obs q.fst_nhds q.snd_nhds.fst_nhds t.fst_nhds q.snd_nhds.snd_nhds⟩
  have r : Returns node (result k p) (admissible n) (jointValue F h p) :=
    ⟨continuous_returns _ _ _ _ a,a⟩
  exact ⟨r,fun _ z y _ e => nearby _ _ _ r z y e⟩

end YMCS.Marked
end

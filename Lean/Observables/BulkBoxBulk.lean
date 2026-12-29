import BulkBoxContinuous

/-!
# The same finite bulk pressure in the plane and ground-energy limits
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.AlongTime.Pressure
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
open YMCS.Marked InfiniteBox
variable {F : Box} {x y z t s K L R ε α μ a b u v w B C : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {l d : ℕ} {S : ℝ}
variable {X Y A : ℕ → ℝ} {f : ℝ → ℝ}
variable {sp : Spectrum F} {V : Spectrum (Stress.rect P)}
variable {Q : Period → ℝ} {r m j N : ℕ} {τ : ℝ}
variable {ι I : Type*} [LinearOrder I] {J : Filter ι} {v₀ : I → ℝ} {D : I → I → I → ℝ}
variable {a₀ t₀ t₁ t₂ t₃ x₀ y₀ x₁ y₁ : I}
variable {β : ℝ}

def pressure (F : Box) := limUnder atTop (fun t => dens F t t t)

theorem bulk (h : Trace F) (p : 0 < L) : Bulk L (dens F) (pressure F) := by
  obtain ⟨z,b⟩ := (thermal h p).bulk (show L ≤ 3*L by linarith)
    (show id (3*L) = 3*id L by rfl)
  rw [pressure,b.1.limUnder_eq]
  exact b

lemma pressure_le (h : Trace F) (p : 0 < t) (a : 0 < x) (b : 0 < y) :
    pressure F ≤ dens F t x y :=
  (bulk h (lt_min p (lt_min a b))).2 _ _ _ (min_le_left _ _)
    ((min_le_right _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans (min_le_right _ _))

theorem continuum (h : Trace F) {t x y : ι → ℝ} (p : Tendsto t J atTop)
    (q : Tendsto x J atTop) (r : Tendsto y J atTop) :
    Tendsto (fun i => dens F (t i) (x i) (y i)) J (𝓝 (pressure F)) :=
  (thermal h one_pos).unrestricted (bulk h one_pos) p q r

theorem surface (h : Trace F) (a : 0 < L) (v : L ≤ R) (i : R ≤ t) (j : R ≤ x) (k : R ≤ y) :
    0 ≤ dens F t x y - pressure F ∧
      R * (dens F t x y - pressure F) ≤ 3*L*(dens F L L L - pressure F) := by
  have b := bulk h a
  have p := a.trans_le v
  exact ⟨sub_nonneg.mpr (pressure_le h (p.trans_le i) (p.trans_le j) (p.trans_le k)),
    (mul_le_mul_of_nonneg_left (sub_le_sub (dens_anti h p p p i j k) le_rfl) p.le).trans
      ((thermal h a).speed b le_rfl v)⟩

theorem ground_limit (sp : Spectrum F) : Tendsto (topDensity sp) atTop (𝓝 (pressure F)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (bulk sp.tr one_pos).1 ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with L p
    exact ge_of_tendsto (time_limit sp p)
      ((eventually_gt_atTop 0).mono fun _ t => pressure_le sp.tr t p p)
  exact (eventually_gt_atTop 0).mono fun _ p => top_le sp p le_rfl

theorem ground_interval (sp : Spectrum F) (p : 0 < L) :
    0 ≤ topDensity sp L - pressure F ∧ topDensity sp L - pressure F ≤
      9/4 * (topDensity sp L - topDensity sp (3*L)) := by
  have a := (ground_limit sp).comp (tendsto_id.atTop_mul_const p)
  exact ⟨sub_nonneg.mpr (ge_of_tendsto (time_limit sp p)
    ((eventually_gt_atTop 0).mono fun _ t => pressure_le sp.tr t p p)),
    le_of_tendsto (a.const_sub _) ((eventually_ge_atTop 3).mono fun _ t => top_pressure sp p t)⟩

#print axioms bulk
#print axioms pressure_le
#print axioms continuum
#print axioms surface
#print axioms ground_limit
#print axioms ground_interval

end YMCS.Five.Exterior.Slab.AlongTime.Pressure

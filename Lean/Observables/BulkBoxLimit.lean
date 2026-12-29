import BulkBoxCorners

/-!
# Existence of the bulk pressure without a thermal rank assumption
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

def Bulk (a : I) (D : I → I → I → ℝ) (z : ℝ) :=
  Tendsto (fun t => D t t t) atTop (𝓝 z) ∧
  ∀ t x y, a ≤ t → a ≤ x → a ≤ y → z ≤ D t x y

theorem Laws.bulk (h : Laws a₀ v₀ D)
    (s : a₀ ≤ t₁) (f : v₀ t₁ = 3*v₀ a₀) : ∃ z, Bulk a₀ D z := by
  haveI : Nonempty I := ⟨a₀⟩
  let g (t : I) := D (max a₀ t) (max a₀ t) (max a₀ t)
  have b : Antitone g := by
    intro i j y
    have a := le_max_left a₀ i
    exact h.down a a a (max_le_max_left _ y) (max_le_max_left _ y) (max_le_max_left _ y)
  have v : BddBelow (Set.range g) := by
    refine ⟨D a₀ a₀ a₀ - 27/8 * (D a₀ a₀ a₀-D t₁ t₁ t₁),?_⟩
    rintro _ ⟨t,rfl⟩
    unfold g
    linarith only [h.any_cube le_rfl s f (le_max_left a₀ t)]
  have z : Tendsto (fun t => D t t t) atTop (𝓝 (⨅ i, g i)) := by
    apply (tendsto_atTop_ciInf b v).congr'
    filter_upwards [eventually_ge_atTop a₀] with t e
    simp only [g,max_eq_right e]
  refine ⟨_,z,fun t x y a b c => le_of_tendsto z ?_⟩
  filter_upwards [eventually_ge_atTop t,eventually_ge_atTop x,eventually_ge_atTop y]
    with i p q r
  exact h.down a b c p q r

theorem Laws.unrestricted (h : Laws a₀ v₀ D) (b : Bulk a₀ D z)
    {t x y : ι → I} (p : Tendsto t J atTop) (q : Tendsto x J atTop) (r : Tendsto y J atTop) :
    Tendsto (fun i => D (t i) (x i) (y i)) J (𝓝 z) := by
  haveI : Nonempty I := ⟨a₀⟩
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  obtain ⟨m,v,w⟩ := ((eventually_ge_atTop a₀).and
    (b.1.eventually (gt_mem_nhds (show z < z+ε by linarith)))).exists
  filter_upwards [p.eventually (eventually_ge_atTop m),q.eventually (eventually_ge_atTop m),
    r.eventually (eventually_ge_atTop m)] with i u c d
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr
    (b.2 _ _ _ (v.trans u) (v.trans c) (v.trans d)))]
  exact sub_lt_iff_lt_add'.mpr ((h.down v v v u c d).trans_lt w)

#print axioms Laws.bulk
#print axioms Laws.unrestricted

end YMCS.Five.Exterior.Slab.AlongTime.Pressure

import BulkBoxRate

/-!
# The pressure inequalities for all continuous heat traces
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

lemma compare_outer {U V W z : ℝ} (i : 0 < x) (j : 0 < y) (a : 0 < s)
    (b : s ≤ t) (c : t ≤ u) (h : V - t*z ≤ U - s*z) (w : u*z ≤ W) :
    t*(V/(t*x*y)-W/(u*x*y)) ≤ s*(U/(s*x*y)-W/(u*x*y)) := by
  have e := a.trans_le b
  have p := e.trans_le c
  field_simp
  linarith only [mul_le_mul_of_nonneg_right h p.le,
    mul_le_mul_of_nonneg_left w (sub_nonneg.mpr b)]

theorem thermal (h : Trace F) (p : 0 < L) : Laws L id (dens F) := by
  refine ⟨fun _ u => p.trans_le u,fun i j k =>
    dens_turn h (p.trans_le i) (p.trans_le j) (p.trans_le k),
    fun i j k b => dens_axis h (p.trans_le i) (p.trans_le j) (p.trans_le k) b,?_⟩
  intro s t u x y a b c d e
  obtain ⟨X,q⟩ := h.lists (p.trans_le b) (p.trans_le c)
  exact compare_outer (p.trans_le b) (p.trans_le c) (p.trans_le a) d e
    (log_mass_anti q (p.trans_le a) d) (log_mass_nn q (p.trans_le (a.trans (d.trans e))))

theorem square_pressure (h : Trace F) (p : 0 < L) (v : 0 < t) (k : 3 ≤ K) :
    dens F t L L - dens F t (K*L) (K*L) ≤
      9/4 * (dens F t L L - dens F t (3*L) (3*L)) :=
  (thermal h (lt_min p v)).square (min_le_left _ _) (min_le_right _ _) (by linarith)
    rfl (mul_le_mul_of_nonneg_right k p.le) le_rfl

theorem top_pressure (sp : Spectrum F) (p : 0 < L) (k : 3 ≤ K) :
    topDensity sp L - topDensity sp (K*L) ≤
      9/4 * (topDensity sp L - topDensity sp (3*L)) := by
  have e : 0 < K := by linarith
  exact le_of_tendsto_of_tendsto ((time_limit sp p).sub (time_limit sp (mul_pos e p)))
    (((time_limit sp p).sub (time_limit sp (by positivity : 0 < 3*L))).const_mul _)
    ((eventually_gt_atTop 0).mono fun _ v => square_pressure sp.tr p v k)

#print axioms compare_outer
#print axioms thermal
#print axioms square_pressure
#print axioms top_pressure

end YMCS.Five.Exterior.Slab.AlongTime.Pressure

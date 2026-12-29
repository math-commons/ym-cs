import BulkBoxBulk

/-!
# The same bounds for the lattice log trace per site, with determinant phase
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

open Stress (leafLog bare_valid)
variable {X₀ Y₀ T₀ : ℕ}

def perSite (β : ℝ) (k : ℤ) (t x y : ℕ) :=
  leafLog β k t x y / ((t:ℝ)*x*y)

lemma two_pos_nat (p : 2 ≤ n) : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)

theorem perSite_laws (b : 0 ≤ β) (k : ℤ) : Laws 2 Nat.cast (perSite β k) := by
  refine ⟨fun _ a => two_pos_nat a,?_,?_,?_⟩
  · intro t x y _ _ _
    rw [perSite,perSite,← log_cycle β k y t x]
    ring
  · intro s t x y a i j e
    have q := (Lattice.density_bounds (bare_valid k x y b) a e).1
    have y₁ := two_pos_nat i
    have y₂ := two_pos_nat j
    have s₀ := two_pos_nat a
    have t₀ := two_pos_nat (a.trans e)
    rw [perSite,perSite]
    field_simp
    change 0 ≤ (t:ℝ)*leafLog β k s x y - s*leafLog β k t x y at q
    linarith only [q]
  intro s t u x y a i j e f
  have q := bare_valid k x y b
  refine compare_outer (two_pos_nat i) (two_pos_nat j) (two_pos_nat a)
    (Nat.cast_le.mpr e) (Nat.cast_le.mpr f) (z:=log (Stress.bareList k β x y 0)) ?_ ?_
  · exact residual_anti q a e
  exact sub_nonneg.mp (residual_nn q (a.trans (e.trans f)))

def latticePressure (β : ℝ) (k : ℤ) :=
  limUnder atTop (fun t => perSite β k t t t)

theorem fixed_lattice (b : 0 ≤ β) (k : ℤ) :
    Bulk 2 (perSite β k) (latticePressure β k) := by
  obtain ⟨z,a⟩ := (perSite_laws b k).bulk (show 2 ≤ (6:ℕ) by decide)
    (show (↑(6:ℕ):ℝ) = 3*↑(2:ℕ) by norm_num)
  rw [latticePressure,a.1.limUnder_eq]
  exact a

theorem lattice_interval (b : 0 ≤ β) (k : ℤ) (a : 2 ≤ n) :
    0 ≤ perSite β k n n n - latticePressure β k ∧
      perSite β k n n n - latticePressure β k ≤
        27/8*(perSite β k n n n - perSite β k (3*n) (3*n) (3*n)) :=
  (perSite_laws b k).interval (fixed_lattice b k) a (by omega) (by push_cast;rfl)

#print axioms two_pos_nat
#print axioms perSite_laws
#print axioms fixed_lattice
#print axioms lattice_interval

end YMCS.Five.Exterior.Slab.AlongTime.Pressure

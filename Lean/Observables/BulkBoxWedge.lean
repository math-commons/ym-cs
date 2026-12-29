import BulkBoxPrice

/-!
# A common enclosure for the finite lattice and its thermodynamic pressure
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

variable {q : Mesh S} {G : ι → Mesh S} {M : ι → ℕ} {α₀ : Axis}
open Torus.Bridge.Chart (dim)

theorem enclosure (p : 0 < g) (k : ℤ) (q : Mesh S) (a : 2 ≤ n) :
    calibrated g k q n n n -
        27/8 * (calibrated g k q n n n - calibrated g k q (3*n) (3*n) (3*n)) ≤
      infiniteLattice g k q ∧ infiniteLattice g k q ≤ calibrated g k q n n n := by
  have e := lattice_interval (positive_beta p q) k a
  have b : 0 < q.a^3 := by have := q.pos;positivity
  unfold calibrated infiniteLattice
  constructor
  · have t := div_le_div_of_nonneg_right e.2 b.le
    rw [sub_div,mul_div_assoc,sub_div] at t
    linarith only [t]
  exact sub_le_sub (div_le_div_of_nonneg_right (sub_nonneg.mp e.1) b.le) le_rfl

lemma wedge (p : 0 < g) (k : ℤ) (q : Mesh S) (a : 2 ≤ n)
    (v : ∀ i, n ≤ size q i) :
    infiniteLattice g k q ≤ observed g k q ∧ observed g k q ≤ calibrated g k q n n n := by
  rw [per_volume p]
  have b := positive_beta p q
  have u := (fixed_lattice b k).2 _ _ _ (a.trans (v 2)) (a.trans (v 0)) (a.trans (v 1))
  have y := (perSite_laws b k).down a a a (v 2) (v 0) (v 1)
  have j : 0 ≤ q.a^3 := pow_nonneg q.pos.le _
  exact ⟨sub_le_sub (div_le_div_of_nonneg_right u j) le_rfl,
    sub_le_sub (div_le_div_of_nonneg_right y j) le_rfl⟩

theorem first_volume (p : 0 < g) (k : ℤ) (q : Mesh S)
    {t x y : ι → ℕ} (a : Tendsto t J atTop) (b : Tendsto x J atTop) (c : Tendsto y J atTop) :
    Tendsto (fun i => calibrated g k q (t i) (x i) (y i)) J (𝓝 (infiniteLattice g k q)) := by
  have z := positive_beta p q
  exact (((perSite_laws z k).unrestricted (fixed_lattice z k) a b c).div_const _).sub_const _

#print axioms enclosure
#print axioms wedge
#print axioms first_volume

end YMCS.Five.Exterior.Slab.AlongTime.Pressure

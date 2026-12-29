import BulkBoxJoint

/-!
# Two square bases suffice to bound both comparisons in the three-trace test
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.AlongTime.Window
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
open YMCS.Marked InfiniteBox
variable {F : Box} {x y z t s K L R ε α μ a b u v w B C : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {l d : ℕ} {S : ℝ}
variable {X Y A : ℕ → ℝ} {f : ℝ → ℝ}
variable {sp : Spectrum F} {V : Spectrum (Stress.rect P)}
variable {Q : Period → ℝ} {r m j N : ℕ} {τ : ℝ}
variable {H : ℝ} {W : Spectrum (Stress.rect Q)} {o : Mesh S}

def coefficient (K : ℝ) := 9/4*K

def strip (F : Box) (H : ℝ) := F 1 1 1 - F H 1 1/H

def spread (F : Box) (H : ℝ) := (F H 1 1 - F H 3 3/9)/H

def total (F : Box) (K H : ℝ) := strip F H + coefficient K * spread F H

lemma strip_nn (h : Trace F) (p : 1 ≤ H) : 0 ≤ strip F H := by
  have y := dens_axis h one_pos one_pos one_pos p
  simpa [strip,LimitRank.dens] using sub_nonneg.mpr y

lemma spread_nn (h : Trace F) (p : 0 < H) : 0 ≤ spread F H := by
  have y := dens_anti h p one_pos one_pos le_rfl (by norm_num : (1:ℝ) ≤ 3) (by norm_num : (1:ℝ) ≤ 3)
  simp only [LimitRank.dens,mul_one] at y
  rw [spread]
  field_simp at y ⊢
  linarith only [y]

lemma spatial (h : Trace F) (v : 3 ≤ H) :
    cost F H ≤ 9/4 * spread F H := by
  have p : 0 < H := by linarith
  have a := Pressure.square_pressure h one_pos p v
  simp only [LimitRank.dens,mul_one] at a
  rw [cost_eq p,spread]
  field_simp at a ⊢
  linarith only [a]

lemma split (F : Box) (p : 0 < H) : start F H = strip F H + cost F H := by
  rw [cost_eq p,start,diff,LimitRank.excess,LimitRank.dens,strip]
  field_simp
  ring

theorem controls (h : Trace F) (b : 1 ≤ K) (v : 3 ≤ H) :
    start F H ≤ total F K H ∧ K*cost F H ≤ total F K H := by
  have p : 0 < H := by linarith
  have u := spread_nn h p
  have d := spatial h v
  rw [total,coefficient,split _ p]
  exact ⟨by linarith only [d,mul_le_mul_of_nonneg_right b u],by
    linarith only [mul_le_mul_of_nonneg_left d (zero_le_one.trans b),strip_nn h (show 1 ≤ H by linarith)]⟩

#print axioms strip_nn
#print axioms spread_nn
#print axioms spatial
#print axioms split
#print axioms controls

end YMCS.Five.Exterior.Slab.AlongTime.Window

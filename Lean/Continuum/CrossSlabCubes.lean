import CrossExteriorControl

/-!
# A two-cube test with uniform operator estimates on one range of shapes

Measure all three lengths in units of the chosen starting scale. Only
two cube densities enter the scalar test. The spatial rectangles still
require a uniform estimate for the transfer.
-/

set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology ComplexConjugate Classical
namespace YMCS.Five.Exterior.Slab
open Torus Torus.ShortTrace

variable {f h b q x y D M t s L : ℝ} {r n : ℕ}
variable {X : ℕ → ℝ} {g : ℝ → ℝ} {F : Box} {τ : ℝ}

open LimitRank

def width (r : ℕ) := 2 * degree r

lemma width_ge (r : ℕ) : 1 ≤ width r := by
  unfold width
  linarith [degree_one r]

def cubeDrop (F : Box) (r : ℕ) :=
  let a := width r
  a^2 * (dens F (1/2) (1/2) (1/2) - dens F a a a)

lemma density_entropy (F : Box) (a : 0 < x) (b : 0 < y) :
    entropy (fun t => F t x y) 1 = (x*y)*(dens F (1/2) x y - dens F 1 x y) := by
  unfold entropy LimitRank.dens
  field_simp

theorem cube_control (a : Trace F) (i : x ∈ Set.Icc 1 (width r))
    (j : y ∈ Set.Icc 1 (width r)) :
    entropy (fun t => F t x y) 1 ≤ cubeDrop F r := by
  have p := one_pos.trans_le i.1
  have q := one_pos.trans_le j.1
  have u : (0:ℝ) < 1/2 := by norm_num
  have v : (1:ℝ)/2 ≤ 1 := by norm_num
  have c := dens_anti a u u u le_rfl (v.trans i.1) (v.trans j.1)
  have d := dens_anti a one_pos p q (width_ge r) i.2 j.2
  have l := dens_anti a u p q v le_rfl le_rfl
  rw [density_entropy F p q]
  unfold cubeDrop
  exact mul_le_mul (by rw [sq]; exact mul_le_mul i.2 j.2 q.le (one_pos.trans_le (width_ge r)).le)
    (sub_le_sub c d) (sub_nonneg.mpr l) (sq_nonneg _)

def Window (F : Box) (r : ℕ) (M : ℝ) :=
  ∀ x ∈ Set.Icc 1 (width r), ∀ y ∈ Set.Icc 1 (width r),
    ∀ X, HeatList (fun t => F t x y) X → Above X r M

def Operators (F : Box) (r : ℕ) (M : ℝ) :=
  ∀ x ∈ Set.Icc 1 (width r), ∀ y ∈ Set.Icc 1 (width r),
    ∃ X, HeatList (fun t => F t x y) X ∧ Witness X r M

theorem Operators.window (a : Operators F r M) : Window F r M := by
  intro x i y j X b
  obtain ⟨Y,h,w⟩ := a _ i _ j
  rw [b.unique h (Eventually.frequently (Eventually.of_forall fun _ => rfl))]
  exact w.above h

theorem slab_start (a : Trace F) (j : 0 < r) (w : Window F r M) {μ : ℝ} (m : 0 < μ)
    (d : cubeDrop F r + overhead r + 2*r*μ ≤ M) : startTest F r 1 μ := by
  intro x u y v X h
  simp only [mul_one] at h
  refine exterior_bound h one_pos j (w x u y v X h) m ?_
  rw [mul_one,mul_one]
  linarith only [d,cube_control a u v]

theorem window_result (a : Trace F) (j : 0 < r) (w : Window F r M)
    (d : cubeDrop F r + overhead r < M) : Result F r := by
  let μ := (M - (cubeDrop F r + overhead r)) / (2*r)
  have c : 0 < M - (cubeDrop F r + overhead r) := sub_pos.mpr d
  have p : 0 < 2*(r:ℝ) := by positivity
  have m : 0 < μ := div_pos c p
  have l : cubeDrop F r + overhead r + 2*r*μ ≤ M := by
    unfold μ
    rw [mul_div_cancel₀ _ p.ne']
    linarith
  exact (eventual_rank a j m (slab_start a j w m l)).result a

/-- No assumption on the splitting inside the trial band. The result
includes a stable multiplicity and exponential estimates on all large
rectangles of bounded aspect ratio. -/
theorem slab_result (a : Trace F) (j : 0 < r) (z : Operators F r M)
    (d : cubeDrop F r + overhead r < M) : Result F r :=
  window_result a j z.window d

end YMCS.Five.Exterior.Slab

import MeshChord
/-!
# A single probe step used for both interpolation and extrapolation
The step is rounded down. No divisibility requirement on the schedule is needed.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset

open Torus.ShortTrace ConvexMesh
namespace SingleCut

variable {m i h t : ℕ} {a f₀ e : ℝ} {f : ℕ → ℝ}

structure Probe (h m i : ℕ) : Prop where
  pos : 0 < i
  lo : (m:ℝ) * i ≤ h
  hi : (h:ℝ) ≤ 2*m*i
  within : i ≤ h

theorem probe (p : 0 < m) (z : m ≤ h) : Probe h m (h/m) := by
  have a : 0 < h/m := Nat.div_pos z p
  have b := Nat.mul_div_le h m
  have v := Nat.mod_add_div h m
  have u := Nat.mod_lt h p
  have k := Nat.le_mul_of_pos_right m a
  have w : h ≤ 2*m*(h/m) := by rw [Nat.mul_assoc]; omega
  exact ⟨a,by exact_mod_cast b,by exact_mod_cast w,Nat.div_le_self _ _⟩

theorem segment (c : Mid f) (p : i ≤ t) :
    (t:ℝ) * (f i - f 0) ≤ i * (f t - f 0) := by
  by_cases z : t = 0
  · have := Nat.eq_zero_of_le_zero (p.trans z.le)
    simp [z,this]
  have q := Nat.pos_of_ne_zero z
  have r := c.residual (f 0) (f t) t
  have s := r.ceiling (E:=0) (by simp [ray_left]) (by simp [ray_right _ _ q]) p
  dsimp only [ray] at s
  rw [← mul_div_assoc] at s
  exact (le_div_iff₀' (Nat.cast_pos.mpr q)).mp (by linarith only [s])

lemma translate (c : Mid f) (n : ℕ) : Mid (fun i => f (n+i)) :=
  fun i j k v => c (n+i) (n+j) (n+k) (by omega)

lemma Probe.upper (v : Probe h m i) (p : 0 < m) (c : Mid f)
    (a₀ : f 0 ≤ f₀) (b : f (h*2) - f 0 ≤ a) (q : 0 ≤ a) :
    f i ≤ f₀ + a/m := by
  have r := segment c (v.within.trans (show h ≤ h*2 by omega))
  push_cast at r
  have n : 0 < (h:ℝ) := Nat.cast_pos.mpr (v.pos.trans_le v.within)
  have j : (i:ℝ)*m ≤ h := by rw [mul_comm]; exact v.lo
  have g : (f i - f 0) * m ≤ a := by
    apply le_of_mul_le_mul_left _ (show 0 < (h:ℝ)*2 by positivity)
    linarith only [mul_le_mul_of_nonneg_right r (Nat.cast_nonneg m),
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b (Nat.cast_nonneg i)) (Nat.cast_nonneg m),
      mul_le_mul_of_nonneg_right j q,mul_nonneg n.le q]
  linarith only [(le_div_iff₀ (Nat.cast_pos.mpr p)).mpr g,a₀]

lemma Probe.lower (v : Probe h m i) (c : Mid f)
    (u : i ≤ t) (w : t ≤ 4*h) (s : f₀ ≤ f 0) (g : f 0 - f i ≤ e) (q : 0 ≤ e) :
    f₀ - 8*m*e ≤ f t := by
  have r := segment c u
  have j : (t:ℝ) ≤ 4*h := by exact_mod_cast w
  have k : (t:ℝ) ≤ 8*m*i := by linarith only [j,v.hi]
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr v.pos : 0 < (i:ℝ))
  linarith only [r,mul_le_mul_of_nonneg_left g (Nat.cast_nonneg t),
    mul_le_mul_of_nonneg_right k q,mul_le_mul_of_nonneg_left s (Nat.cast_nonneg i)]

end SingleCut

#print axioms SingleCut.probe
#print axioms SingleCut.segment
#print axioms SingleCut.translate
#print axioms SingleCut.Probe.upper
#print axioms SingleCut.Probe.lower

end FiveBox
end YMCS.Marked.FiniteLevel

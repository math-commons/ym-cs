import ExteriorRealFit
/-! The extended fit on all real spatial pairs. Only cyclic symmetry is used. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

variable {D d m : ℕ} {M z b s : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

def wide (r : ℕ) := Set.Icc (1:ℝ) (2*degree r)

lemma wide_pos (h : x ∈ wide r) : 0 < x := one_pos.trans_le h.1

def close (F : Box) (d z ε t x y : ℝ) := |F t x y - (log d + z*t*x*y)| ≤ ε

lemma close_cycle (a : Trace F) (ht : 0 < t) (hx : 0 < x) (hy : 0 < y) :
    close F b z ε t x y ↔ close F b z ε y t x := by
  unfold close
  rw [a.turn ht hx hy,show z*t*x*y = z*y*t*x by ring]

lemma close_step (a : Trace F) (hx : 0 < x) (hy : 0 < y)
    (hb : 0 < b) (dr : b ≤ r) (he : 0 ≤ ε) (hs : ε ≤ 1/2)
    (h : ∀ t ∈ band, close F b z ε t x y) (ht : t ∈ wide r) :
    close F b z (amp r*ε) t x y := by
  obtain ⟨X,k⟩ := a.lists hx hy
  unfold close at *
  rw [show z*t*x*y = t*(z*x*y) by ring]
  refine real_fit k hb dr he hs ?_ t ht
  intro s i
  rw [show s*(z*x*y)=z*s*x*y by ring]
  exact h s i

theorem square_fit (a : Trace F) (hb : 0 < b) (dr : b ≤ r) (he : 0 ≤ ε)
    (hs : amp r*ε ≤ 1/2)
    (h : ∀ t ∈ band, ∀ x ∈ band, ∀ y ∈ band, close F b z ε t x y)
    (ht : t ∈ band) (hx : x ∈ wide r) (hy : y ∈ wide r) :
    close F b z (amp r*(amp r*ε)) t x y := by
  have p := pos ht
  have q := wide_pos hx
  have v := wide_pos hy
  have w (u : ℝ) (hu : u ∈ band) : close F b z (amp r*ε) u t x := by
    apply (close_cycle a (pos hu) p q).mpr
    refine close_step a (pos hu) p hb dr he ((le_mul_of_one_le_left he (amp_one r)).trans hs)
      (fun s i => ?_) hx
    exact (close_cycle a (pos i) (pos hu) p).mpr (h t ht s i u hu)
  exact (close_cycle a p q v).mpr (close_step a p q hb dr
    (mul_nonneg (zero_le_one.trans (amp_one _)) he) hs w hy)

def expense (r : ℕ) (ε : ℝ) :=
  (2*(r:ℝ)+7)^r * (2*r*(amp r*(amp r*ε)))

theorem time_fit (a : Trace F) (hb : 0 < b) (dr : b ≤ r) (he : 0 ≤ ε)
    (hs : amp r*(amp r*ε) ≤ 1/2)
    (h : ∀ t ∈ band, ∀ x ∈ band, ∀ y ∈ band, close F b z ε t x y)
    (hx : x ∈ wide r) (hy : y ∈ wide r) (hm : 0 < m) (hm' : m ≤ r+1) :
    |exp (F m x y - m*(z*x*y)) - b| ≤ expense r ε := by
  obtain ⟨X,k⟩ := a.lists (wide_pos hx) (wide_pos hy)
  have j := le_mul_of_one_le_left he (amp_one r)
  have v := le_mul_of_one_le_left (he.trans j) (amp_one r)
  have g (i : ℕ) (p : 1 ≤ i) (q : i ≤ 3) :
      |F i x y - (log b + i*(z*x*y))| ≤ amp r*(amp r*ε) := by
    rw [show (i:ℝ)*(z*x*y) = z*i*x*y by ring]
    exact square_fit a hb dr he (v.trans hs) h
      (show (i:ℝ) ∈ band from ⟨by exact_mod_cast p,by exact_mod_cast q⟩) hx hy
  have u := (he.trans j).trans v
  refine (integer_fit k hb u hs g m hm).trans ?_
  exact mul_le_mul ((pow_le_pow_left₀ (by positivity)
    (show 2*b+7 ≤ 2*(r:ℝ)+7 by linarith) _).trans
    (pow_le_pow_right₀ (by linarith) (by omega : m-1 ≤ r)))
    (mul_le_mul_of_nonneg_right (by linarith : 2*b ≤ 2*(r:ℝ)) u)
    (by positivity) (by positivity)

end Exterior
end YMCS.Five
end

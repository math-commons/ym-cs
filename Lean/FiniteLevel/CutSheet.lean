import SiteStride
import ProbeScale
/-!
# Two interchangeable ordinary time directions on the same mesh
In a slice the spectator width is held fixed. The input square
corresponds to the line at width twice the time sampling step.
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

abbrev Surface := ℕ → ℕ → ℝ

def pt (Z : Surface) (h t x : ℕ) := Z (h*t) (h*x)
def baseLine (Z : Surface) (h t : ℕ) := pt Z h t 2
def slide (Z : Surface) (h i t : ℕ) := Z (h*t) (h*2+i)

structure Sheet (Z : Surface) (h : ℕ) : Prop where
  pos : 0 < h
  flip : ∀ t x, Z t x = Z x t
  list : ∀ x, ∃ w, Padded (fun t => Z (h*t) x) w
  convex : ∀ t, Mid (fun i => Z t (h+i))

variable {Z : Surface} {h x d m t n i : ℕ} {b : ℝ}

lemma Sheet.samples (c : Sheet Z h) (x : ℕ) :
    ∃ w, Padded (fun t => pt Z h t x) w := c.list (h*x)

lemma Sheet.slide_list (c : Sheet Z h) (i : ℕ) :
    ∃ w, Padded (slide Z h i) w := c.list _

lemma Sheet.nonneg (c : Sheet Z h) (p : 0 < t) (x : ℕ) :
    0 ≤ pt Z h t x := by
  obtain ⟨w,a⟩ := c.samples x
  have v := a.2.2 t p
  exact (tsum_nonneg fun j => pow_nonneg (a.1 j) t).trans_eq v.tsum_eq

lemma Sheet.shifted (c : Sheet Z h) (t : ℕ) : Mid (fun i => slide Z h i t) := by
  have w := translate (c.convex (h*t)) h
  simpa only [slide,← Nat.add_assoc,show h+h=h*2 by omega] using w

lemma Sheet.power (c : Sheet Z h) (t : ℕ) (p : 0 < n) :
    pt Z h t (2*n) ≤ baseLine Z h t ^ n := by
  obtain ⟨_,a⟩ := c.samples t
  have w := moment_le a (by decide : 0 < 2) p
  unfold baseLine pt
  rw [c.flip,c.flip (h*t) (h*2)]
  exact w

structure Start (Z : Surface) (h d m : ℕ) (b : ℝ) : Prop where
  sheet : Sheet Z h
  scale : Scale d b m
  near : ThreeNear (baseLine Z h) d (allowance m)

lemma Start.line (s : Start Z h d m b) (p : 0 < n) (q : n ≤ 12*m) :
    |baseLine Z h n - d| ≤ 8*(n:ℝ)^2 * allowance m := by
  obtain ⟨_,a⟩ := s.sheet.samples 2
  exact line_control a s.near p (by linarith only [s.scale.enough q])

lemma Start.bounded (s : Start Z h d m b) (p : 0 < n) (q : n ≤ 12*m) :
    baseLine Z h n ≤ b := by
  linarith only [(abs_le.mp (s.line p q)).2,s.scale.enough q,s.scale.base]

lemma Start.six (s : Start Z h d m b) (p : 0 < n) (q : n ≤ 6) :
    |baseLine Z h n - d| ≤ 288*allowance m := by
  have z : (n:ℝ) ≤ 6 := by exact_mod_cast q
  have := s.scale.pos
  exact (s.line p (by omega)).trans (mul_le_mul_of_nonneg_right
    (by linarith only [pow_le_pow_left₀ (Nat.cast_nonneg n) z 2]) s.scale.positive.le)

end SingleCut

#print axioms SingleCut.Sheet.samples
#print axioms SingleCut.Sheet.nonneg
#print axioms SingleCut.Sheet.shifted
#print axioms SingleCut.Sheet.power
#print axioms SingleCut.Start.line
#print axioms SingleCut.Start.bounded
#print axioms SingleCut.Start.six

end FiveBox
end YMCS.Marked.FiniteLevel

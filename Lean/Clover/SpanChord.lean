import WideTest
import JensenBoxes
/-!
# Uniform logarithmic interpolation through a middle sample
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.WindowTest
open Torus Torus.ObservationGrid Five Five.Exterior Five.Exterior.Slab InfiniteBox
open FiveBox
open Torus.ShortTrace (Padded)
variable {B : Schedule} {l j t x y a b c i s n m r Q d : ℕ}
variable {U : Modes} {F : Logs} {p q u v ε : ℝ}
variable {L : ℕ} {C z : ℝ} {w Z : ℕ → ℝ}

open FiveBox.ConvexMesh
variable {f : ℕ → ℝ} {N H : ℕ}

lemma full (mid : Mid f) (h : 0 < N) (g : H+H = N)
    (e : f 0 + f N - 2*f H ≤ ε) (j : i ≤ N) :
    -ε ≤ f i - ray (f 0) (f N) N i ∧ f i - ray (f 0) (f N) N i ≤ 0 := by
  let d := fun i => f i - ray (f 0) (f N) N i
  have m : Mid d := mid.residual _ _ _
  have u : d 0 = 0 := by simp [d,ray_left]
  have v : d N = 0 := by simp [d,ray_right _ _ h]
  have lo : -ε ≤ 2*d H := by
    have a : (H:ℝ)+H=N := by exact_mod_cast g
    have y : (N:ℝ)*((f N-f 0)/N) = f N-f 0 := mul_div_cancel₀ _ (by positivity)
    unfold d ray
    rw [← show (H:ℝ)+H=N from a,add_mul] at y
    rw [a] at y
    linarith only [e,y]
  have top (k : ℕ) (p : k ≤ N) : d k ≤ 0 := m.ceiling u.le v.le p
  have q := m i H (N-i) (by omega)
  exact ⟨show -ε ≤ d i by linarith only [lo,q,top (N-i) (by omega)],top i j⟩

lemma line_mid (B : Schedule) (l j : ℕ) (u : 0 < x) (v : 0 < y) :
    Mid (fun i => B.logs l j (i+1,x,y)) := by
  have e (i : ℕ) :
      B.logs l j (i+1,x,y) = B.pathLog l j y (i*B.count j) x := by
    rw [B.path_match l j y u (by omega : 0 < i+1)
      (by rw [Nat.add_mul,one_mul,Nat.add_comm])]
    exact (B.rotation l j _ _ _ u v (by omega : 0 < i+1)).symm
  intro a b c g
  simp only [e]
  exact B.path_mid l j y x (a*B.count j) (b*B.count j) (c*B.count j)
    (by rw [← add_mul,g,add_mul])

#print axioms full
#print axioms line_mid

end YMCS.Marked.FiniteLevel.WindowTest

import DiskDepth
/-!
# One fixed aspect and two signed integrals at any rank ceiling
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.ThinDisk
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
variable {p r n m K i : ℕ} {x y t s h d D B R C b ε : ℝ}

open FiveBox FiveBox.CapSignal
variable {l : ℕ} {P : Period → ℝ}

def panelCap (r n : ℕ) := ((r:ℝ)+1)*(1-(depth r * aspect n)^2)
def wallCap (r n : ℕ) := ((r:ℝ)+1)*(1-depth r * aspect n)

lemma thin (o : 0 < n) : aspect n ≤ 1/2 := by
  have a : (1:ℝ) ≤ n := by exact_mod_cast o
  exact one_div_le_one_div_of_le (by norm_num) (by linarith : (2:ℝ) ≤ n+1)

theorem two_boxes (a : 0 < r) (i : 0 < n)
    (e : C ≤ panelCap r n) (q : passes l n C) : ThermalBound.Scalar l r := by
  obtain ⟨P,p,_⟩ := Descent.common_profile (l:ℤ) one_pos
  obtain ⟨m,x⟩ := read_bound q p
  have u : Stable (Stress.rect P) r :=
    Thin.reaches (exact_depth a) p one_pos (aspect_pos n) (thin i) e
      ⟨_,scale_pos (regularGrid m) n,x⟩
  exact (AlongTime.Window.standard_iff (l:=l) (r:=r) p).mp u

theorem panel_iff (a : 0 < r) (i : 0 < n) (c : (r:ℝ) < C)
    (e : C ≤ panelCap r n) : passes l n C ↔ ThermalBound.Scalar l r := by
  refine ⟨two_boxes a i e,fun h => ?_⟩
  obtain ⟨m,q⟩ := (late_bound h c (n:=n) (thin i)).exists
  exact ⟨m,q.frequently⟩

theorem wall (a : 0 < r) (i : 0 < n) (z : 0 < b)
    (e : 1 ≤ b * wallCap r n)
    (q : ∃ᶠ j in atTop, Wall.wins l n m j b) : ThermalBound.Scalar l r := by
  obtain ⟨P,p,_⟩ := Descent.common_profile (l:ℤ) one_pos
  have s := scale_pos (regularGrid m) n
  obtain ⟨Y,w⟩ := (unpriced one_pos p s).lists two_pos two_pos
  have u := le_of_mul_le_mul_left ((Wall.share_limit p z q w).trans e) z
  apply (AlongTime.Window.standard_iff (l:=l) (r:=r) p).mp
  exact (sufficient a).population p one_pos s
    ⟨Y,w,(Thin.top_cover w (aspect_pos n) (thin i) (depth_nn _) u).trans (depth_fits _)⟩

#print axioms thin
#print axioms two_boxes
#print axioms panel_iff
#print axioms wall

end YMCS.Marked.FiniteLevel.ThinDisk

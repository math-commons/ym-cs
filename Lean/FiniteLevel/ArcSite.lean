import ArcRank
/-!
# Stabilization of the physical profile from the thin square
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.ThinDisk
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
variable {p r n m K i : ℕ} {x y t s h d D B R C b ε : ℝ}

open Five
variable {F : Box}

namespace Arc
open Metric

open FiveBox FiveBox.CapSignal
variable {P : Period → ℝ} {k : ℤ} {g L : ℝ} {X : ℕ → ℝ}

def EnoughAt (r n : ℕ) :=
  ∀ F : Box, Short F r (aspect n/4) → Stable F r

lemma trigger (o : 0 < r) (h : height r (demand r) ≤ n) : EnoughAt r n :=
  fun _ a => a.rank o h

theorem EnoughAt.physical (e : EnoughAt r n) (i : 0 < n) (a : Candidate g k P)
    (q : 0 < g) (j : 0 < L) (w : HeatList (fun s => box P L s 2 2) X)
    (u : mass (Exterior.thermal X (aspect n)) ≤ testPrice r) : Stable (Stress.rect P) r := by
  have p : 0 < 4*L := by positivity
  have b := unpriced q a p
  have w' : HeatList (fun s => box P (4*L) (s/4) (1/2) (1/2)) X := by
    simpa only [Five.box,show ∀ s : ℝ, s/4*(4*L) = s*L from fun _ => by ring,
      show 1/2*(4*L) = 2*L by ring] using w
  have z := Short.of_heat b w' (aspect_pos n) ((thin i).trans (by norm_num)) u
  obtain ⟨d,s,l,f,v⟩ := e _ z
  obtain ⟨μ,t,h⟩ := v.fast l b
  exact ⟨_,s,l,f,InfiniteBox.Cylinder.uniform_log
    (ThermalBound.resize p h) l (div_pos t p)⟩

variable {l : ℕ}

theorem EnoughAt.partition (e : EnoughAt r n) (i : 0 < n)
    (u : passes l n (testPrice r)) : ThermalBound.Scalar l r := by
  obtain ⟨P,p,_⟩ := Descent.common_profile (l:ℤ) one_pos
  obtain ⟨m,x⟩ := read_bound u p
  have j := scale_pos (regularGrid m) n
  obtain ⟨Y,w⟩ := (unpriced one_pos p j).lists two_pos two_pos
  exact (AlongTime.Window.standard_iff (l:=l) (r:=r) p).mp
    (e.physical i p one_pos j w ((at_most_count w (aspect_pos n)).trans x))

theorem EnoughAt.wall (e : EnoughAt r n) (i : 0 < n)
    (u : pinned l r n) : ThermalBound.Scalar l r := by
  obtain ⟨m,v⟩ := u
  obtain ⟨P,p,_⟩ := Descent.common_profile (l:ℤ) one_pos
  have j := scale_pos (regularGrid m) n
  obtain ⟨Y,w⟩ := (unpriced one_pos p j).lists two_pos two_pos
  have d := one_div_pos.mpr (testPrice_pos r)
  have y := Wall.share_limit p d v w
  have b := le_of_mul_le_mul_left (y.trans
    (by rw [one_div,inv_mul_cancel₀ (testPrice_pos r).ne'] :
      (1:ℝ) ≤ 1/testPrice r*testPrice r)) d
  exact (AlongTime.Window.standard_iff (l:=l) (r:=r) p).mp (e.physical i p one_pos j w b)

#print axioms trigger
#print axioms EnoughAt.physical
#print axioms EnoughAt.partition
#print axioms EnoughAt.wall
end Arc
end YMCS.Marked.FiniteLevel.ThinDisk

import CapDyadicMesh
/-!
# Exact thermal rank from one order-eight cut integral comparison on thin boxes
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong.Eight

namespace CapSignal
variable {l n m r : ℕ} {c : Free.Span} {C : ℝ} {P : Period → ℝ}


/-- For fixed margin, one sufficiently wide spatial square is enough.
The threshold is uniform in the level. Its value is not computed. -/
theorem exact_panels (o : 0 < r) (j : (r:ℝ) < C) (v : C < (r:ℝ)+1) :
    ∀ᶠ n in atTop, ∀ l : ℕ, passes l n C ↔ ThermalBound.Scalar l r := by
  obtain ⟨D,h⟩ := (Thin.enough o).exists
  filter_upwards [aspect_zero.eventually Thin.short,
    ((Thin.cap_limit r D).comp aspect_zero).eventually (lt_mem_nhds v)] with n b w
  have v' : C < ((r:ℝ)+1)*(1-(D*aspect n)^2) := w
  have b' : aspect n ≤ 1/2 := b.2
  intro l
  constructor
  · intro z
    obtain ⟨P,p,_⟩ := Descent.common_profile (l:ℤ) one_pos
    obtain ⟨m,x⟩ := read_bound z p
    have u : Stable (Stress.rect P) r :=
      Thin.reaches h p one_pos (aspect_pos n) b' v'.le ⟨_,scale_pos (regularGrid m) n,x⟩
    exact (AlongTime.Window.standard_iff (l:=l) (r:=r) p).mp u
  · intro z
    obtain ⟨m,d⟩ := (late_bound z j (n:=n) b').exists
    exact ⟨m,d.frequently⟩

theorem unbounded_iff (o : 0 < r) (j : (r:ℝ) < C) (v : C < (r:ℝ)+1) :
    (∃ᶠ n in atTop, passes l n C) ↔ ThermalBound.Scalar l r := by
  have h := exact_panels o j v
  constructor
  · intro w
    obtain ⟨_,p,q⟩ := (w.and_eventually h).exists
    exact (q l).mp p
  intro w
  exact (h.mono fun _ q => (q l).mpr w).frequently

def bounded (l : ℕ) := ∃ C : ℝ, ∃ᶠ n in atTop, passes l n C

lemma passes.mono {D : ℝ} (h : passes l n C) (q : C ≤ D) : passes l n D := by
  obtain ⟨m,v⟩ := h
  refine ⟨m,(v.and_eventually (part_positive _ (grid_even m) l n 2)).mono ?_⟩
  exact fun _ b => le_trans b.1 (mul_le_mul_of_nonneg_right q b.2.le)

theorem bounded_iff : bounded l ↔ ∃ r, ThermalBound.Scalar l r := by
  constructor
  · rintro ⟨C,v⟩
    obtain ⟨r,u⟩ := exists_nat_gt C
    let d := r+1
    have q : C < (d:ℝ) := by unfold d; push_cast; linarith
    refine ⟨d,(unbounded_iff (show 0 < d by unfold d; omega)
      (show (d:ℝ) < d + 1/2 by linarith) (by linarith)).mp ?_⟩
    exact v.mono fun _ h => h.mono (by linarith)
  rintro ⟨r,h⟩
  have o : 0 < r := by obtain ⟨_,_,_,_,_,a,b,_⟩ := h; exact a.trans_le b
  exact ⟨_,(unbounded_iff o (show (r:ℝ) < r + 1/2 by linarith) (by linarith)).mpr h⟩

theorem bounded.plane (h : bounded l) : Constructed l := by
  obtain ⟨_,s⟩ := bounded_iff.mp h
  exact construct s

#print axioms exact_panels
#print axioms unbounded_iff
#print axioms passes.mono
#print axioms bounded_iff
#print axioms bounded.plane

end CapSignal
end FiveBox
end YMCS.Marked.FiniteLevel

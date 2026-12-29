import SignedFiveRoomLayer
import SignedFiveShortSeam
/-! Apply the pooled estimate in a selected direction. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


open Torus.Bridge
open Real
variable {i s d g a b u : ℕ} {C δ : ℝ}

variable {n w j : ℕ} {B D H E W t : ℝ} {P Q : Probe → ℕ → ℝ → Prop}
variable {M : Shape} {f : Probe} {σ : Perm} {e : Axis}

theorem room_across (p : 0 ≤ β) (h : 0 < i) (v : 0 ≤ D) (b : RoomFor r i n s)
    (a : PooledRate β k s m d r i D) (c : Across σ r 1 s P f n t)
    (u : N = dim s m d ∘ σ) (w : M = dim (span r i) m d ∘ σ) (l : σ e = 2)
    (q : ∀ g j y, 0 < j → j ≤ n → P g j y → readout β k M (expand r e i g) ≤
        exp (((2*i:ℕ):ℝ) * (B*y + j*C))) :
    readout β k N f ≤ exp (B*t + n*(C+share i D)) := by
  rw [u,read_order p]
  refine room_layer h v b a c fun g j y _ h₀ v₀ d₀ => ?_
  have z := q (relabel σ.symm g) j y h₀ v₀ d₀
  rw [w,read_order p,rename_expand,l,undo_rev] at z
  exact z

theorem room_weighted (p : 0 ≤ β) (h : 0 < i) (v : 0 ≤ D) (b : RoomFor r i n s)
    (z : 1 ≤ W) (a : PooledRate β k s m d r i D) (c : Across σ r 1 s P f n t)
    (u : N = dim s m d ∘ σ) (w : M = dim (span r i) m d ∘ σ) (l : σ e = 2)
    (q : ∀ g j y, 0 < j → j ≤ n → P g j y → readout β k M (expand r e i g) ≤
        exp ((((2*i:ℕ):ℝ)*W) * (B*y + j*C))) :
    readout β k N f ≤ exp (W * (B*t + n*(C+share i D))) := by
  refine (room_across (B:=W*B) (C:=W*C) p h v b a c u w l ?_).trans (exp_le_exp.mpr ?_)
  · intro g j y j₀ g₀ v₀
    refine (q g j y j₀ g₀ v₀).trans_eq ?_
    congr 1
    ring
  linarith only [mul_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) n)
    (share_nonneg i v)) (sub_nonneg.mpr z)]

end YMCS.Marked.Shell.LocalPhase
end

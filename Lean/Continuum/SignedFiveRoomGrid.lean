import SignedFiveRoomAcross
/-! A three-direction chessboard estimate with the total free length in each direction. -/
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

def TripleRate (β : ℝ) (k : ℤ) (r i s m d : ℕ) (C D E : ℝ) :=
  PooledRate β k d m s r i C ∧ PooledRate β k m s (span r i) r i D ∧
    PooledRate β k s (span r i) (span r i) r i E

def loadPrice (i : ℕ) (H E D C : ℝ) := H+share i E+share i D+share i C

set_option maxHeartbeats 600000 in
theorem room_grid (p : 0 ≤ β) (h : 0 < i)
    (c : 0 ≤ C) (d₀ : 0 ≤ D) (e : 0 ≤ E)
    (a : TripleRate β k r i s m d C D E) (b : Grid r 1 s m d P f n t)
    (u : RoomFor r i n s) (v : RoomFor r i n m) (l : RoomFor r i n d)
    (q : ∀ g j y, 0 < j → P g j y →
      readout β k (board r i) (fill r i g) ≤
        exp (((2*i:ℕ):ℝ)^3 * (B*y + j*H))) :
    readout β k (dim s m d) f ≤ exp (B*t + n*loadPrice i H E D C) := by
  let z := ((2*i:ℕ):ℝ)
  have w : 1 ≤ z := by unfold z; exact_mod_cast (show 1 ≤ 2*i by omega)
  refine room_across (B:=B) (C:=H+share i E+share i D) p h c l a.1 b (d_second _ _ _)
    (d_second s m (span r i)) (by decide : second 1 = 2) ?_
  intro g j y _ j₁ b₁
  refine room_weighted (W:=z) (B:=B) (C:=H+share i E) p h d₀ (v.fewer j₁) w a.2.1
    (seam_one i b₁) (d_first _ _ _) (d_first s (span r i) (span r i))
    (by decide : first 0 = 2) ?_
  intro g₀ j y _ j₂ b₂
  refine room_weighted (W:=z*z) (B:=B) (C:=H) p h e (u.fewer (j₂.trans j₁))
    (one_le_mul_of_one_le_of_one_le w w)
    a.2.2 (seam_zero i b₂) rfl (M:=board r i) rfl (by decide : (Equiv.refl Axis) 2 = 2) ?_
  intro v j y l₃ _ b₃
  obtain ⟨x,⟨u,t,rfl⟩,rfl⟩ := b₃
  rw [show ((2*i:ℕ):ℝ)*(z*z) = ((2*i:ℕ):ℝ)^3 by unfold z; ring]
  exact q u j y l₃ t

end YMCS.Marked.Shell.LocalPhase
end

import SignedFiveSubrows
/-! Two free slices at the seam suffice even when the number of reflections is large. -/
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

def share (i : ℕ) (D : ℝ) := D / ((2*i:ℕ):ℝ)

lemma share_nonneg (i : ℕ) (p : 0 ≤ D) : 0 ≤ share i D :=
  div_nonneg p (Nat.cast_nonneg _)

theorem room_layer (h : 0 < i) (v : 0 ≤ D) (b : RoomFor r i n s)
    (a : PooledRate β k s m d r i D) (c : Layer r 1 s P f n t)
    (q : ∀ g j u, block r 2 g → 0 < j → j ≤ n → P g j u →
      readout β k (dim (span r i) m d) (expand r 2 i g) ≤
        exp (((2*i:ℕ):ℝ) * (B*u + j*C))) :
    readout β k (dim s m d) f ≤ exp (B*t + n*(C+share i D)) := by
  obtain ⟨x,e,rfl,w⟩ := c
  have y := a x 2 (by decide) e (b.total (occupied w) e)
  let z := ((2*i:ℕ):ℝ)
  let V := fun g => readout β k (dim (span r i) m d) (expand r 2 i g)
  have r₀ : x.bill V ≤ exp (z*B*t+n*(z*C)) := by
    refine subrows w (fun _ => readout_nn _ _ _ _) fun g j u a₀ b₀ c₀ q₀ => ?_
    exact (q g j u a₀ b₀ c₀ q₀).trans_eq (by unfold z; congr 1; ring)
  apply le_of_pow_le_pow_left₀ (by omega : 2*i ≠ 0) (exp_pos _).le
  refine (y.trans (mul_le_mul_of_nonneg_right r₀ (exp_pos _).le)).trans ?_
  rw [← exp_nat_mul,← exp_add,exp_le_exp]
  have l : (x.count:ℝ) ≤ n := by exact_mod_cast occupied w
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right l v)).trans_eq ?_
  change z*B*t+n*(z*C)+n*D = z*(B*t+n*(C+D/z))
  have y₀ : 0 < z := by unfold z; positivity
  field_simp
  ring

end YMCS.Marked.Shell.LocalPhase
end

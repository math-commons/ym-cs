import SignedFiveTilt
/-! Lift all the plaquettes of a local energy to a periodic comparison board. -/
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


variable {M : Shape} {i : ℕ} {v : ℝ}

def next (a : Index) (i : Axis) : Index := a + Pi.single i 1

lemma lift_step (N : Shape) (a : Index) (i : Axis) :
    Torus.step (locate N a) i = locate N (next a i) := by
  funext d
  by_cases e : d = i
  · subst d
    simp [Torus.step,locate,next]
  simp [Torus.step,locate,next,e]

lemma lift_link (b : ∀ d, m+1 ≤ (N d).val) (U : Field M) {a : Index}
    (h : ∀ d, a d ≤ m) (j : Axis) :
    unpack (N:=N) (input U) (locate N a,j) = U (locate M a,j) := by
  have e : (fun d => (locate N a d).val) = a := by
    funext d
    simp only [locate,ZMod.val_natCast,Nat.mod_eq_of_lt (lt_of_lt_of_le
      (Nat.lt_succ_of_le (h d)) (b d))]
  simp only [unpack,e]
  rfl

lemma lift_cost (b : ∀ d, m+1 ≤ (N d).val) (U : Field M) :
    cost m (unpack (N:=N) (input U)) = cost m U := by
  refine sum_congr rfl fun x _ => ?_
  let a : Index := fun d => (x d).val
  have f (d : Axis) : a d ≤ m := (x d).isLt.le
  have h (j d : Axis) : next a j d ≤ m := by
    have y : a d < m := (x d).isLt
    by_cases e : d = j
    · subst d
      simpa [next] using y
    simp [next,e,y.le]
  change pointCost _ (locate N a) = pointCost _ (locate M a)
  simp only [pointCost,face,lift_step,lift_link b U f,lift_link b U (h _)]

def Rare (m : ℕ) (v : ℝ) (F : Field N → ℂ) :=
  ∀ U, F U ≠ 0 → v ≤ cost m U

lemma mask_spends (b : ∀ d, m+1 ≤ (N d).val) (h : Box r F)
    (s : Rare m v F) (j : Fin 4) (i : ℕ) : Spends r i m v (mask h j) := by
  intro U u
  rw [← lift_cost b U]
  apply s
  intro e
  apply u
  fin_cases j <;> simp [mask,coord,e]

end YMCS.Marked.Shell.LocalPhase
end

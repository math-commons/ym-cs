import SignedFivePlaces
/-! The linear row placement is an actual torus translation. -/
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
variable {ι : Type}  {w s d y a b n j : ℕ}
variable {x : ι → Index} {u : ι → Probe} {q : Mesh 1}

variable {f : Probe} {t c l : ℝ} {i : ℕ}

variable {S : Finset (Site N)} {u₁ : Site N → Probe}

def clockIndex (j : ℕ) (x : Site N) (d : Axis) :=
  if d = 2 then turnAt (N 2).val j (x 2).val else (x d).val

def clockShift (N : Shape) (j : ℕ) : Site N :=
  fun d => if d = 2 then -(j:ZMod (N d).val) else 0

lemma clock_site (x : Site N) (z : j ≤ (N 2).val) :
    locate N (clockIndex j x) = x + clockShift N j := by
  funext d
  by_cases v : d = 2
  · subst d
    simp only [locate,clockIndex,clockShift,if_true,Pi.add_apply,turnAt]
    split
    next h => rw [Nat.cast_sub h,ZMod.natCast_zmod_val,sub_eq_add_neg]
    next h =>
      rw [Nat.cast_sub (by omega : j ≤ (x 2).val + (N 2).val),Nat.cast_add,
        ZMod.natCast_zmod_val,ZMod.natCast_self,add_zero,sub_eq_add_neg]
  simp [locate,clockIndex,clockShift,v]

lemma clock_in (q : Mesh 1) (A : Finset (Site q.sides)) (z : j ≤ lengthT q) :
    Placed q A (clockIndex j) := by
  constructor
  · intro x _ y _ e
    have p := congrArg (locate q.sides) e
    rw [clock_site x z,clock_site y z] at p
    exact add_right_cancel p
  intro x _ d h
  simp only [clockIndex,if_neg h]
  exact (x d).val_lt

lemma clock_origin (A : Finset (Site N)) (h : w*A.card < (N 2).val) :
    ∃ j ≤ (N 2).val, FitsRow A (instant (clockIndex j)) w ((N 2).val-1) := by
  obtain ⟨j,v,e⟩ := rotate_row (u:=fun x : Site N => (x 2).val) (fun x _ => (x 2).val_lt) h
  refine ⟨j,v,?_⟩
  have t : instant (clockIndex (N:=N) j) = fun i => turnAt (N 2).val j (i 2).val := by
    funext i
    simp only [instant,clockIndex,if_true]
  rwa [t]

end YMCS.Marked.Shell.LocalPhase
end

import SignedFiveRange
/-! Direct copies of prescribed sites occupy distinct time slots in the replicated shape. -/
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

variable {ι : Type} {x : ι → Index} {u₀ : ι → Probe}

variable {q : Mesh 1} {c l : ℝ}

open Torus.Vacuum.Forest
variable {w₀ : ι → Index}

variable {η : ℝ} {S : Finset (Site N)}

variable {P : Mesh 1 → Prop} {K : ℝ}

variable {α : Type} [Fintype α] {w : ℕ} {u : α → Index}

def twin (N : Shape) (r : ℕ) (y : Index) (j : ℕ) :=
  locate N y + displacement r N 2 j

def Internal (N : Shape) (r : ℕ) (y : Index) :=
  y 2 < r+1 ∧ ∀ d : Axis, d ≠ 2 → y d < (N d).val

lemma twin_transverse {y : Index} (p : Internal N r y) (j : ℕ) {d : Axis} (h : d ≠ 2) :
    (twin N r y j d).val = y d := by
  simp [twin,displacement,locate,Pi.single_eq_of_ne h,ZMod.val_natCast,
    Nat.mod_eq_of_lt (p.2 d h)]

lemma twin_time {y : Index} (p : Internal N r y) (j : Fin i)
    (q : span r i ≤ (N 2).val) :
    (twin N r y j 2).val = span r j.val + y 2 := by
  have l : span r j.val + y 2 < span r (j.val+1) := by
    simp only [span,mul_add,add_mul,mul_one]
    have := p.1
    omega
  have t : span r (j.val+1) ≤ span r i :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ j.isLt)
  simp only [twin,Pi.add_apply,locate,displacement,Pi.single_eq_same,← Nat.cast_add,
    ZMod.val_natCast,add_comm (y 2),Nat.mod_eq_of_lt (l.trans_le (t.trans q))]

lemma twin_unique {y z : Index} (p : Internal N r y) (v : Internal N r z)
    (j k : Fin i) (q : span r i ≤ (N 2).val)
    (e : twin N r y j = twin N r z k) : y = z ∧ j = k := by
  have b := congrArg ZMod.val (congrFun e 2)
  rw [twin_time p j q,twin_time v k q] at b
  have l := p.1
  have a := v.1
  have f := congrArg (fun x : ℕ => x/(r+1)) b
  simp only [span,add_comm _ (y 2),add_comm _ (z 2),
    Nat.add_mul_div_right _ _ (Nat.succ_pos _),Nat.div_eq_of_lt l,Nat.div_eq_of_lt a] at f
  have h : j = k := Fin.ext (by omega)
  subst k
  refine ⟨funext fun d => ?_,rfl⟩
  by_cases s : d = 2
  · subst d
    omega
  rw [← twin_transverse p j s,← twin_transverse v j s,e]

end YMCS.Marked.Shell.LocalPhase
end

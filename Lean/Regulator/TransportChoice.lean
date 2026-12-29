import TransportSpin
open Matrix Filter Finset
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator Classical
namespace YMCS.Torus.WilsonFree.Layers
noncomputable section
variable {N : Shape}
variable {S H L E A B C : Kernel N}

variable {P : Kernel N} {m : ℕ}

open Cells
variable {l : ℕ+} {M : Shape} {i j : Axis}

variable {φ : Site N → ZMod l.val} {d : ZMod l.val}

lemma choose_double (i : Axis) (A B : Kernel N) :
    choose (gate N i) A B + choose (gate N i) A B =
      A+B-(A*G N i-B*G N i) := by
  rw [choose,add_add_add_comm _ (B * _),← mul_add,← mul_add,sub_add_sub_comm,gate_twice]
  noncomm_ring

lemma hop_choice (U : Field N) (i : Axis) :
    kernel U i = choose (gate N i) (flight U i) (star (flight U i)) := by
  apply cancel_twice
  rw [choose_double]
  ext a b
  simp only [Matrix.add_apply,Matrix.sub_apply]
  rw [spin_return,G,spin_entry]
  simp only [kernel,of_apply,hop,star_eq_conjTranspose,conjTranspose_apply,flight,
    apply_ite star,star_zero]
  by_cases h : a.2.2 = b.2.2
  · simp [h]
    ring
  · simp [h,Ne.symm h]
    ring

lemma hop_pow (U : Field N) (i : Axis) (m : ℕ) :
    kernel U i ^ m =
      choose (gate N i) (flight U i ^ m) (star (flight U i) ^ m) := by
  rw [hop_choice,select_pow (gate_projection _ _) (pass_gate i (flight_comm _ _ _))
    (pass_gate i (flight_back _ _ _))]

lemma screen_gate (f : Site N → Prop) (i : Axis) : Commute (gate N i) (screen f) := by
  apply pass_gate
  apply Commute.symm
  apply screen_commute
  intro a b h
  have g : a.1 = b.1 := by
    by_contra e
    exact h (by simp [G,spin,e])
  rw [g]

lemma hop_cycle (U : Field N) (i : Axis) (p : Advances φ 1 (flight U i)) :
    Cycle (keep φ) (kernel U i) l.val := by
  rw [hop_choice]
  exact p.cycles.combine p.reverse_cycles (gate_projection _ _) (pass_gate _ (flight_comm _ _ _))
    (pass_gate _ (flight_back _ _ _)) (screen_gate _ _)
end
end YMCS.Torus.WilsonFree.Layers

import SignedFiveCoreChoice
/-! Lift a block selection to a total selection rule. -/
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


variable {n j : ℕ} {v u B C l c t : ℝ} {q : Mesh 1}
variable {x : Fin n → Site N} {A : Fin n → Field N → ℂ}
variable {J : (Field N → ℂ) → ℂ}

open MarkFlow Torus.Vacuum.Forest
variable {M : Shape} {o : ℕ+} {τ θ : ℝ}
variable {X : Comparison.Test N}

variable {R P : Selection}

def compatibleTest (o : ℕ+) (N : Shape) (T : ∀ M, Comparison.Test (Cells.fine o M)) :
    Comparison.Test N :=
  if h : ∃ M, N = Cells.fine o M then
    cast (congrArg Comparison.Test h.choose_spec.symm) (T h.choose)
  else Comparison.Test.sure N

lemma compatible_yes (o : ℕ+) (M : Shape) (T : ∀ M, Comparison.Test (Cells.fine o M)) :
    compatibleTest o (Cells.fine o M) T = T M := by
  let h : ∃ M', Cells.fine o M = Cells.fine o M' := ⟨M,rfl⟩
  have e : h.choose = M := by
    funext i
    apply PNat.eq
    apply Nat.eq_of_mul_eq_mul_left o.pos
    exact congrArg PNat.val (congrFun h.choose_spec.symm i)
  rw [compatibleTest,dif_pos h]
  exact (cast_eq_iff_heq.mpr (by rw [e]))

def chooseCore (o : ℕ+) {τ : ℝ} (p : 0 < τ) : Selection :=
  fun q => compatibleTest o q.sides (fun M => coreGate o M q p)

lemma reliable_core (o : ℕ+) (k : ℤ) (p : 0 < τ) : Reliable k (chooseCore o p) := by
  intro L h n j
  filter_upwards [joint_complex k h o p n j] with q r
  have a (N : Shape) (e : q.sides = N) (x : Fin n → Site N) (A : Fin n → Field N → ℂ)
      (v : ∀ i, Box 7 (A i)) :
      ‖weigh (beta 1 q.a) k (compatibleTest o N (fun M => coreGate o M q p)).rest
        (scatter x A)‖ ≤ q.a^(j+1) := by
    by_cases g : ∃ M, N = Cells.fine o M
    · obtain ⟨M,rfl⟩ := g
      rw [compatible_yes]
      exact (r M e).reject p x A v
    rw [compatibleTest,dif_neg g]
    simp only [weigh,Comparison.Test.rest,Comparison.Test.sure,sub_self,Complex.ofReal_zero,
      mul_zero,Torus.expectation,integral_zero,zero_div,norm_zero]
    exact (pow_pos q.pos _).le
  exact a _ rfl

end YMCS.Marked.Shell.LocalPhase
end

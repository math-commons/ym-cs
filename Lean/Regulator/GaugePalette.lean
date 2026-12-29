import GaugeSeparation
import GaugeLinear
set_option autoImplicit false
open Finset Filter Matrix
open scoped Topology Classical Matrix.Norms.L2Operator
namespace YMCS.Torus.GaugeCover
noncomputable section
open Vacuum Vacuum.Forest Vacuum.Slice Vacuum.Slice.Continuation
variable {M : Shape} {k h n : ℕ} {I J : Type} {s t u r δ ε : ℝ}

abbrev Code := Axis → Bool

structure Atlas (X B : Type) where
  home : ℕ → X → B
  ref : ℕ → X → SU
  dest : B → Code → B
  back : B → Code → SU

variable {X B : Type}

def Atlas.near (A : Atlas X B) (k : ℕ) (s : ℝ) :=
  ∀ (n j : ℕ), j < n → n < k → ∀ x, ∃ c,
    A.home j x = A.dest (A.home n x) c ∧
    op.d (A.ref j x) (A.back (A.home n x) c * A.ref n x) ≤ s

def Atlas.turn (A : Atlas X B) (G : Fin k → B → SU) (x : X) (i : Fin k) :=
  G i (A.home i.val x) * A.ref i.val x

def Atlas.model (A : Atlas X B) (G : Fin k → B → SU) (o : B)
    (c : Fin k → Code) (i : Fin k) :=
  G i (A.dest o (c i)) * A.back o (c i)

lemma Atlas.fit {A : Atlas X B} (u : A.near (k+1) s)
    (G : Fin k → B → SU) (x : X) :
    ∃ c, ∀ i, op.d (A.turn G x i) (A.model G (A.home k x) c i * A.ref k x) ≤ s := by
  choose c m v using fun i : Fin k => u k i.val i.isLt (by omega) x
  refine ⟨c,fun i => ?_⟩
  rw [turn,model,m i,mul_assoc,op.left]
  exact v i

def Full {I : Type} (a : I → ℝ) :=
  (∀ i, a i ∈ Set.Icc (0:ℝ) 1) ∧ ∃ i, a i = 1

lemma drop_last {a : Fin (k+1) → ℝ} (p : Full a) (v : a (Fin.last k) < 1) :
    Full (fun i : Fin k => a i.castSucc) := by
  refine ⟨fun i => p.1 _,?_⟩
  obtain ⟨i,h⟩ := p.2
  cases i using Fin.lastCases with
  | last => exact (v.ne h).elim
  | cast i => exact ⟨i,h⟩

def Patch (k : ℕ) (δ s : ℝ) :=
  ∀ {X B : Type} (A : Atlas X B), A.near k s → ∃ G : Fin k → B → SU,
    ∀ x a, Full a → δ ≤ ‖lin (A.turn G x) a‖

lemma patch_zero : Patch 0 1 1 := by
  intro X B A _
  exact ⟨fun i => Fin.elim0 i,fun _ _ p => by obtain ⟨i,_⟩ := p.2; exact Fin.elim0 i⟩

lemma append_turn (A : Atlas X B) (G : Fin k → B → SU) (g : B → SU)
    (x : X) (a : Fin (k+1) → ℝ) :
    lin (A.turn (Fin.snoc G g) x) a =
      lin (A.turn G x) (fun i => a i.castSucc) +
        a (Fin.last k) • (g (A.home k x) * A.ref k x).val := by
  rw [lin_cast]
  simp only [Atlas.turn,Fin.snoc_castSucc,Fin.snoc_last,Fin.val_castSucc,Fin.val_last]
  rfl

end
end YMCS.Torus.GaugeCover

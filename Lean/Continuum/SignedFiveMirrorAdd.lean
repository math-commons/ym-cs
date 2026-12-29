import SignedFiveSensor
/-! Spend part of the insertion budget on the present layer. -/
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


open Torus.Vacuum.Forest Torus.Vacuum.Slice
open Torus.Vacuum.Colour YMCS.LatticePaths Torus.Schur.Estimate
open YMCS.TreeQuotient (segment rev)
open scoped Matrix.Norms.L2Operator
variable {M : Shape} {o : ℕ+} {v ρ t : ℝ} {R d : ℕ}
variable {x y z : Site N} {U V : Field N} {W : Field M}

variable {H : Comparison.Test N} {Y : Site N → Comparison.Test N}
variable {E : Finset (Site N)} {B : ℝ}

variable {A : Site M → Comparison.Test M} {D : Finset (Site M)}
variable {g : Comparison.Test M} {i : Site M}

open MarkFlow
variable {q : Mesh 1} {s K c τ : ℝ} {j n w : ℕ}
variable {T : Field (Cells.fine o M) → ℂ} {z₀ : ℂ} {P : Cut o M}

open Torus.Bridge
variable {f : Site N → Probe} {S : Finset (Site N)}

variable {C : Channel q.sides M}

variable {cap : Mesh 1 → ℕ} {θ : ℝ}

variable {F₀ G₀ : Field (Cells.fine o M) → ℂ}
variable {J : Comparison.Test N} {g₀ : Comparison.Test M}

lemma Sensors.more (h : Sensors r n H) (a : r ≤ R) (v : n ≤ m) : Sensors R m H := by
  obtain ⟨S,Y,e,b,c₀⟩ := h
  exact ⟨S,Y,e.trans v,fun x U V t => b x U V (t.grow a),c₀⟩

lemma sense_unit (N : Shape) (r n : ℕ) : Sensors r n (Comparison.Test.sure N) :=
  ⟨∅,fun _ => Comparison.Test.sure N,by simp,fun x => sensitive_sure x _,by ext; simp [hit,
    Comparison.Test.sure]⟩

lemma Sensitive.single (a : Sensitive x r H) : Sensors r 1 H := by
  refine ⟨{x},fun i => if x = i then H else Comparison.Test.sure N,by simp,?_,?_⟩
  · intro i
    dsimp only
    split
    next v => subst i; exact a
    exact sensitive_sure _ _
  funext U
  simp [hit]

lemma Mirror.with_test (b : Mirror q r t w n j F G) (a : Sensors r n H) :
    Shield q r t w j (markedBy G H) (inspect F H) := by
  obtain ⟨S,Y,u,l,e⟩ := a
  have h := b _ _ u l
  unfold markedBy inspect
  rw [e]
  exact h

theorem Mirror.add (b : Mirror q r t w (n+m) j F G) (a : Sensors r m H) :
    Mirror q r t w n j (markedBy F H) (markedBy G H) := by
  intro S Y e v
  have h := b.with_test (Sensors.mix (H:=hit Y S) (n:=n) ⟨S,Y,e,v,rfl⟩ a)
  rw [inspect_mark]
  have u : markedBy (markedBy G H) (hit Y S) = markedBy G (pairTest (hit Y S) H) := by
    funext U
    simp only [markedBy,pairTest,mul_smul]
  rw [u]
  exact h

end YMCS.Marked.Shell.LocalPhase
end

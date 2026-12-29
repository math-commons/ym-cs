import SignedFivePairAlarm
/-! Add the fine flatness condition without restricting the signed input measure. -/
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

open MarkFlow
variable {δ : ℝ}

open Torus.Vacuum.Forest

variable {R E A B : Finset (Site N)}

variable {M : Shape} {o : ℕ+} {τ ρ : ℝ}
variable {X : Site M → Site N} {D H : Finset (Site M)} {B₀ : Site M → Probe}

variable {Y : Site M → Comparison.Test M} {W : Field M} {z : Site M}
open Torus.Vacuum.Colour

def blendGate (t : ℝ) (S : Finset (Site N)) (u : Site N → Probe) :=
  fun i => eitherProbe (anyFace t) (if i ∈ S then u i else zeroTest)

lemma blend_signal (S : Finset (Site N)) (h : ∀ i, PatchSignal w m ρ (u₁ i))
    (g : 0 < m) (e : 2 ≤ w) (b : ρ ≤ t) (i : Site N) :
    PatchSignal w m ρ (blendGate t S u₁ i) := by
  apply (fine_patch g e b).either
  split
  · exact h i
  exact ⟨fun _ _ _ => rfl,fun _ _ z => (z rfl).elim⟩

lemma bypass_pair (t : ℝ) (b : 0 ≤ t) (S : Finset (Site N)) (u : Site N → Probe) (U : Field N) :
    bypass id univ (blendGate t S u) U = (if flat t U then 1 else 0) * bypass id S u U := by
  have e : bypass id univ (allSignals N t) U = if flat t U then 1 else 0 := by
    simpa only [gate,hit,prod_empty,one_mul,pass,Comparison.Test.rest,examine,bypass,id_eq]
      using at_all_faces U b
  rw [← e]
  simp only [bypass,blendGate,eitherProbe,sub_sub_cancel,prod_mul_distrib,id_eq,allSignals]
  congr 1
  rw [← prod_filter_of_ne (p:=fun i => i ∈ S)]
  · simp only [filter_mem_eq_inter,univ_inter]
    exact prod_congr rfl fun i h => by rw [if_pos h]
  intro i _ h
  by_contra g
  exact h (by simp [g,zeroTest])

end YMCS.Marked.Shell.LocalPhase
end

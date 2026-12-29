import PeriodicReal

/-!
# Exactly n minus one scalar convergence tests for every admitted periodic law
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Filter
open scoped Topology ComplexConjugate Classical ComplexOrder NNReal InnerProductSpace
namespace YMCS.Marked.InfiniteBox.Periodic
open Torus Torus.Bridge Torus.Rigid
open Discrete
open Corner.Clover (Growing Tracks recordAt)
open Choice (Converges mixture Probability Tests sumAt character)
open Selected (Model)
open Multiples (Sectors)
variable {α β : Type*} {φ : Filter α} {η : α → Filter β} {G : α → Mesh 1}
variable {r s n m l : ℕ} {a : Plan m} {D : Period} {u : Period}
variable {O : α → Observation 1 m} {Y : α → Locations m} {D₀ : α → Period}
variable {p : Fin m → Label} {ξ : Locations m}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {F : CommonTime.Flow E} {ψ : StateWord → E} {R₀ : E →L[ℂ] E →L[ℂ] E}
variable {h : Model l r n F ψ R₀} {S : Sectors F ψ R₀ n} {q : Fin n → ℝ}
variable {A : α → StateWord → ℂ} {C : β → StateWord → ℂ} {f : α → ℂ} {g : β → ℂ}
variable {V : Ultrafilter α} {W : Ultrafilter β}
variable {χ : StateWord → ℂ} {x : StateWord} {R : Fin m → StateWord}

open Torus.ObservationGrid (cell)
variable {B : α → Cylinder.Base} {τ : α → Option ℝ}

variable {i : Fin m} {c : Fin m → ℂ}

variable {U : α → Partial i} {K : Estimator S i R}

open Matrix
variable {W₀ : Fin n → StateWord} {j : Fin n} {M : Matrix (Fin n) (Fin n) ℂ}

variable {T : RealTest S j W₀} {V₀ : α → Partial j}

def RealTest.observe (T : RealTest S j W₀) (v : Partial j) := extract j T.usePart v

lemma RealTest.limit (T : RealTest S j W₀) (b : Reads φ A W₀ V₀)
    (k : Choice.Converges φ A χ) :
    Tendsto (fun i => T.observe (V₀ i)) φ (𝓝 (T.observe (few j W₀ χ))) :=
  ((extract_cont j T.usePart).tendsto _).comp (b.tends k)

theorem RealTest.test (T : RealTest S j W₀) (a : Admits φ A S)
    (b : Reads φ A W₀ V₀) (p : Probability q) :
    Choice.Converges φ A (mixture S q) ↔
      Tendsto (fun i => T.observe (V₀ i)) φ (𝓝 (T.observe (few j W₀ (mixture S q)))) := by
  refine ⟨T.limit b,fun v => (T.estimator.iff a b p).mpr ?_⟩
  have y := (T.cont.tendsto _).comp v
  rw [show T.decode (T.observe (few j W₀ (mixture S q))) = q from T.exact _ p] at y
  exact y

theorem RealTest.reference (T : RealTest h.S j W₀) (a : Admits φ A h.S)
    (b : Reads φ A W₀ V₀) :
    Choice.Converges φ A (Choice.mean l) ↔
      Tendsto (fun i => T.observe (V₀ i)) φ (𝓝 (T.observe (few j W₀ (Choice.mean l)))) := by
  obtain ⟨p,e⟩ := Choice.reference h.scalar h.theory h.rep h.S
  rw [e]
  exact T.test a b p

theorem RealTest.unique [φ.NeBot] (T : RealTest S j W₀) (a : Admits φ A S)
    (b : Reads φ A W₀ V₀) :
    (∃! q, Probability q ∧ Choice.Converges φ A (mixture S q)) ↔
      ∀ k, ∃ z, Tendsto (fun i => T.observe (V₀ i) k) φ (𝓝 z) := by
  constructor
  · rintro ⟨q,⟨_,v⟩,_⟩ k
    exact ⟨_,tendsto_pi_nhds.mp (T.limit b v) k⟩
  intro u
  obtain ⟨V,d⟩ := Ultrafilter.exists_le φ
  obtain ⟨q,z,v⟩ := a V d
  have k := T.limit (b.refine d) v
  have w : Choice.Converges φ A (mixture S q) := by
    apply (T.test a b z).mpr
    refine tendsto_pi_nhds.mpr fun j => ?_
    obtain ⟨_,t⟩ := u j
    rwa [← tendsto_nhds_unique (t.mono_left d) (tendsto_pi_nhds.mp k j)]
  exact ⟨q,⟨z,w⟩,fun _ y => tendsto_nhds_unique (T.estimator.tracks b y.1 y.2)
    (T.estimator.tracks b z w)⟩

theorem RealTest.predicts (T : RealTest S j W₀) (a : Admits φ A S)
    (b : Reads φ A W₀ V₀) (w : Agrees φ A f x) :
    Tendsto (fun i => f i - mixture S (T.decode (T.observe (V₀ i))) x) φ (𝓝 0) :=
  T.estimator.predicts a b w

#print axioms RealTest.limit
#print axioms RealTest.test
#print axioms RealTest.reference
#print axioms RealTest.unique
#print axioms RealTest.predicts

end YMCS.Marked.InfiniteBox.Periodic

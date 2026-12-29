import PeriodicRead

/-!
# Decode all weights using just one real number per retained rational word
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

structure RealTest (S : Sectors F ψ R₀ n) (j : Fin n) (W : Fin n → StateWord) where
  usePart : Fin n → Bool
  decode : Readings j → Fin n → ℝ
  cont : Continuous decode
  valid (v : Readings j) : Probability (decode v)
  exact (q : Fin n → ℝ) : Probability q → decode (extract j usePart (few j W (mixture S q))) = q

def inverseRead (M : Matrix (Fin n) (Fin n) ℂ) (p : Fin n → ℝ) (j : Fin n)
    (v : Readings j) :=
  normalize p (fun i => ((M⁻¹ *ᵥ augment j v) i).re)

lemma inverse_cont (M : Matrix (Fin n) (Fin n) ℂ) (p : Fin n → ℝ) (j : Fin n) :
    Continuous (inverseRead M p j) := by
  have y : Continuous (fun v => M⁻¹ *ᵥ augment j v) :=
    continuous_const.matrix_mulVec (augment_cont j)
  exact (normalize_cont p).comp (continuous_pi fun k =>
    Complex.continuous_re.comp ((continuous_apply k).comp y))

theorem real_test (h : Model l r n F ψ R₀) (b : Choice.Tests F ψ W₀ j) :
    Nonempty (RealTest h.S j W₀) := by
  obtain ⟨e,w⟩ := select_rows (table_det h b) (univ.erase j)
  let M := readingTable h.S W₀ j e
  have z : IsUnit M.det := isUnit_iff_ne_zero.mpr w
  have p := (Choice.reference h.scalar h.theory h.rep h.S).1
  refine ⟨e,inverseRead M h.S.weight j,inverse_cont ..,fun _ => normalize_probability p _,?_⟩
  intro q a
  unfold inverseRead
  rw [table_mul h W₀ j e a,mulVec_mulVec,M.nonsing_inv_mul z,one_mulVec]
  exact normalize_fix a _

theorem real_rational (h : Model l r n F ψ R₀) :
    ∃ (Q : Fin n → Mass.Trial) (j : Fin n), Nonempty (RealTest h.S j (Mass.word ∘ Q)) := by
  have a := Choice.rational h.scalar h.theory
  rw [h.S.count h.scalar h.theory h.rep] at a
  obtain ⟨Q,k,b⟩ := a
  exact ⟨Q,k,real_test h b⟩

def RealTest.estimator (T : RealTest S j W₀) : Estimator S j W₀ where
  predict := T.decode ∘ extract j T.usePart
  cont := T.cont.comp (extract_cont ..)
  valid _ := T.valid _
  exact := T.exact

#print axioms inverse_cont
#print axioms real_test
#print axioms real_rational

end YMCS.Marked.InfiniteBox.Periodic

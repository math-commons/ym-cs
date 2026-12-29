import PeriodicOmit

/-!
# One continuous probability estimator from one fewer rational readings than sectors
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

def estimate (i : Fin m) (c : Fin m → ℂ) (U : Fin n → Fin m → ℂ)
    (p : Fin n → ℝ) (v : Partial i) :=
  normalize p (fun j => (∑ k, U j k * fill i c v k).re)

structure Estimator (S : Sectors F ψ R₀ n) (i : Fin m) (R : Fin m → StateWord) where
  predict : Partial i → Fin n → ℝ
  cont : Continuous predict
  valid (v : Partial i) : Probability (predict v)
  exact (q : Fin n → ℝ) : Probability q → predict (few i R (mixture S q)) = q

lemma estimate_cont (i : Fin m) (c : Fin m → ℂ) (U : Fin n → Fin m → ℂ) (p : Fin n → ℝ) :
    Continuous (estimate i c U p) := by
  apply (normalize_cont p).comp
  refine continuous_pi fun j => Complex.continuous_re.comp ?_
  exact continuous_finsetSum _ fun k _ => continuous_const.mul ((continuous_apply k).comp (fill_cont i c))

theorem make (h : Model l r n F ψ R₀) (a : Choice.Tests F ψ R i) :
    Nonempty (Estimator h.S i R) := by
  obtain ⟨b,c,d,o⟩ := a
  obtain ⟨U,w⟩ := Choice.recover h.scalar h.theory h.rep h.S b
  have u := (Choice.reference h.scalar h.theory h.rep h.S).1
  refine ⟨estimate i c U h.S.weight,estimate_cont ..,fun _ => normalize_probability u _,?_⟩
  intro q z
  have r : sumAt c R (mixture h.S q) = 1 := by
    rw [← (Choice.law_of_integral h.S q).eval,d]
    have g := (Choice.law_of_integral h.S q) empty
    rwa [(Space.vac_proj _ _).mpr h.theory.vacuum.2,h.normalized z] at g
  unfold estimate
  rw [fill_exact r o]
  have y (j) : (∑ k, U j k * (mixture h.S q ∘ R) k).re = q j :=
    congrArg Complex.re (w q j)
  simp_rw [y]
  exact normalize_fix z _

theorem rational (h : Model l r n F ψ R₀) :
    ∃ (Q : Fin (Module.finrank ℂ (fixedSpace F)) → Mass.Trial)
      (i : Fin (Module.finrank ℂ (fixedSpace F))),
      Nonempty (Estimator h.S i (Mass.word ∘ Q)) := by
  obtain ⟨Q,i,b⟩ := Choice.rational h.scalar h.theory
  exact ⟨Q,i,make h b⟩

#print axioms estimate_cont
#print axioms make
#print axioms rational

end YMCS.Marked.InfiniteBox.Periodic

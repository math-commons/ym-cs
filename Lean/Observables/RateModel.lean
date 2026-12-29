import RateLimit

/-!
# A finite list of d inverse volumes shared by all rectangular targets
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical NNReal ComplexConjugate
namespace YMCS.Marked.Corner.Clover.Rate
open Five.Exterior.Counts.Crossover (Peer Scale bases bases_pos curve series volumeAt Least
  recover_finite monoSum monoSum_eq spectrumSet monoSum_curve multiplicity)
open InfiniteBox
open InfiniteBox.Choice (Probability mixture character)
open InfiniteBox.Selected (Model)
open InfiniteBox.Multiples (Sectors)
open Torus Torus.ShortTrace Torus.ObservationGrid
variable {l d n m k s t : ℕ} {x y z σ : ℝ} {i j : Fin m} {a b : Fin m → ℝ}
variable {α : Type} {φ : Filter α} {V : Ultrafilter α} {G H : α → Mesh 1}
variable {L T U : α → ℕ} {S₀ : Finset ℝ} {c : ℝ → ℝ}

open Five.Exterior.Counts.Crossover (longer)
variable {f : Mesh 1 → ℝ}

variable {G₁ H₁ : α → Mesh 1} {L₁ T₁ : α → ℕ}
variable {p q : ℝ}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {F : CommonTime.Flow E} {ψ : StateWord → E} {R₀ : E →L[ℂ] E →L[ℂ] E}
variable {r : ℕ} {h : Model l r n F ψ R₀} {p₀ i₀ : Fin n} {R : Fin n → StateWord}
open Periodic (RealTest regulator)
variable {D : RealTest h.S p₀ R} {q₀ : Fin n → ℝ}
variable {A₀ : Fin d → ℝ≥0} {C₀ : Fin n → ℝ → ℝ}
variable {W : α → Mesh 1}

variable {J₀ : α → ℂ} {x₀ : StateWord}
variable {O : α → Observation 1 m} {ξ : Locations m} {u₀ : Period}

structure Parameters (d : ℕ) (D : RealTest h.S p₀ R) where
  least : Least l d
  copies : Fin n → ℕ
  total : ∑ i, copies i = d
  live : ∀ i, 0 < copies i
  counts : ∀ i, d * h.S.weight i = (copies i:ℝ)

theorem parameters (v : Least l d) (D : RealTest h.S p₀ R) :
    Nonempty (Parameters d D) := by
  obtain ⟨m,u,b⟩ := Quantized.sharp_partition v h.theory h.rep h.S
  obtain ⟨_,q⟩ := v.domain
  have p := Nat.cast_ne_zero (R:=ℝ) |>.mpr q.rank.ne'
  exact ⟨v,m,u,fun i => (b i).1,fun i => by rw [(b i).2,mul_div_cancel₀ _ p]⟩

variable (P : Parameters d D)

def Parameters.rate (i : Fin n) (j : Fin (P.copies i)) := coefficient (measure D i) j

def Parameters.weight (a X : ℝ) (i : Fin n) := contribution D i (P.copies i) a X

def Parameters.price (a X : ℝ) := ∑ i, P.weight a X i

def Parameters.share (a X : ℝ) := fun i => P.weight a X i / P.price a X

lemma Parameters.formula (a X : ℝ) (i : Fin n) :
    P.weight a X i = ∑ j, Real.exp (-(P.rate i j a * X)) := rfl

lemma Parameters.small (i : Fin n) (j : Fin (P.copies i))
    (v : Tendsto (fun s => (G s).a) φ (𝓝 0)) :
    Tendsto (fun s => P.rate i j (G s).a) φ (𝓝 0) :=
  coefficient_limit P.least D i (P.counts i) j v

lemma Parameters.positive (a X : ℝ) (i : Fin n) : 0 < P.weight a X i := by
  rw [P.formula]
  exact sum_pos (fun _ _ => Real.exp_pos _) ⟨⟨0,P.live i⟩,mem_univ _⟩

lemma Parameters.cost (a X : ℝ) : 0 < P.price a X :=
  sum_pos (fun i _ => P.positive a X i) ⟨p₀,mem_univ _⟩

theorem Parameters.prob (a X : ℝ) : Probability (P.share a X) := by
  refine ⟨fun i => (div_pos (P.positive a X i) (P.cost a X)).le,?_⟩
  unfold share
  rw [← sum_div]
  exact div_self (P.cost a X).ne'

#print axioms parameters
#print axioms Parameters.formula
#print axioms Parameters.small
#print axioms Parameters.positive
#print axioms Parameters.cost
#print axioms Parameters.prob

end YMCS.Marked.Corner.Clover.Rate

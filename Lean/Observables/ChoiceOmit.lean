import ChoiceMixture

/-!
# A test list can omit one word by normalization at the vacuum
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Real
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Choice
open Cylinder
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Torus.ShortTrace Torus.ObservationGrid Five.Exterior
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
  {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
  {P : Plan m} {D : Plan n} {L : Period} {G : Mesh 1 → Mesh 1}
  {X Y T U V μ C u v : ℝ} {A B : Beam} {Z₀ : Period → ℝ} {W : ℕ → ℝ} {f : ℝ → ℝ}
open Five.Exterior.LimitRank (Z)
variable {z : ℝ}
open LimitRank (Fast pref Uniform)
variable {sp : Spectrum (Stress.rect Z₀)} {κ η δ ε γ M ρ σ : ℝ} {i : ℕ}
variable {ι : Type*} {J : Filter ι} {B₀ : ι → Base} {times : ι → ℝ} {N₀ : ι → ℕ}


open scoped NNReal InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {ψ : StateWord → E} {F : CommonTime.Flow E}
open CommonTime (invariant)
open ThermalBound (Scalar)
open FourStrip (contract total contract_limit linear)
variable {R : Fin m → StateWord} {c₀ : Fin m → ℂ}

open Space (vacuumPart)
open Multiples (Sectors Represents cardPair profile)
variable {S : Cylinder.Base} {ρ₀ : Option ℝ} {τ : ι → Option ℝ}
variable {χ : StateWord → ℂ} {R₀ : E →L[ℂ] E →L[ℂ] E}

variable [CompleteSpace E]
open FourStrip (centered_front centered projected inner_linear)
open Quantized (rows)

variable {D₀ : E →ₗ[ℂ] ℂ} {S₀ : Sectors F ψ R₀ n} {j : Fin n}

lemma Complete.vacuum (b : Complete F ψ R) (t : InfiniteBox.Theory l F ψ) :
    ∃ c : Fin m → ℂ, FourStrip.linear c (rows F ψ R) = ψ empty ∧ ∃ i, c i ≠ 0 := by
  obtain ⟨c,h⟩ := b.2 _ t.vacuum.2
  refine ⟨c,h,?_⟩
  by_contra! k
  simp only [FourStrip.linear,k,zero_smul,sum_const_zero] at h
  have a := t.vacuum.1
  rw [← h,norm_zero] at a
  exact zero_ne_one a

lemma complete_sum {f g : StateWord → ℂ} {u : Fin m → ℂ} {i : Fin m}
    (a : sumAt u R f = sumAt u R g) (b : u i ≠ 0)
    (h : ∀ j, j ≠ i → f (R j) = g (R j)) : ∀ j, f (R j) = g (R j) := by
  intro j
  by_cases w : j = i
  · subst j
    have c := sub_eq_zero.mpr a
    unfold sumAt at c
    rw [← sum_sub_distrib,sum_eq_single i] at c
    · exact mul_left_cancel₀ b (sub_eq_zero.mp c)
    · exact fun j _ v => by rw [h j v,sub_self]
    exact fun t => (t (mem_univ _)).elim
  exact h j w

def Tests (F : CommonTime.Flow E) (ψ : StateWord → E) (R : Fin m → StateWord) (i : Fin m) :=
  Complete F ψ R ∧ ∃ u, FourStrip.linear u (rows F ψ R) = ψ empty ∧ u i ≠ 0

theorem omit_one (s : Scalar l r) (t : InfiniteBox.Theory l F ψ) :
    ∃ (R : Fin (Module.finrank ℂ (fixedSpace F)) → StateWord) (i : Fin (Module.finrank ℂ (fixedSpace F))),
      Tests F ψ R i := by
  obtain ⟨R,b⟩ := tests s t
  obtain ⟨u,h,i,y⟩ := b.vacuum t
  exact ⟨R,i,b,u,h,y⟩

theorem Tests.detect {i : Fin m} (b : Tests F ψ R i) (t : InfiniteBox.Theory l F ψ)
    {D₁ : E →ₗ[ℂ] ℂ} {χ₁ : StateWord → ℂ}
    (h : RepresentsLaw F ψ D₀ χ) (w : RepresentsLaw F ψ D₁ χ₁)
    (v : χ empty = χ₁ empty) (a : ∀ j, j ≠ i → χ (R j) = χ₁ (R j)) : χ = χ₁ := by
  obtain ⟨b,u,k,o⟩ := b
  apply b.determines h w
  refine complete_sum (u:=u) ?_ o a
  rw [← h.eval,← w.eval,k]
  rw [← h,← w,(Space.vac_proj _ _).mpr t.vacuum.2] at v
  exact v

#print axioms Complete.vacuum
#print axioms complete_sum
#print axioms omit_one
#print axioms Tests.detect

end YMCS.Marked.InfiniteBox.Choice

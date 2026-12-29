import ChoiceRecovery

/-!
# The closed sum of the sectors with nonzero probability
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Real
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Selected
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
open Choice (Probability character mixture reflection)
open CommonTime (Gap excited Active)

variable {D₀ : E →ₗ[ℂ] ℂ} {S₀ : Sectors F ψ R₀ n} {j : Fin n}

variable {q : Fin n → ℝ} {u₀ v₀ : Fin n → ℂ} {x₀ y₀ : E} {t₀ : ℝ≥0}

structure Model (l r n : ℕ) (F : CommonTime.Flow E) (ψ : StateWord → E)
    (R₀ : E →L[ℂ] E →L[ℂ] E) where
  scalar : Scalar l r
  theory : InfiniteBox.Theory l F ψ
  rep : Represents F ψ R₀
  S : Sectors F ψ R₀ n

variable (h : Model l r n F ψ R₀)

def Model.keep (q : Fin n → ℝ) : Submodule ℂ E where
  carrier := {x | ∀ i, q i = 0 → h.S.proj i x = 0}
  zero_mem' := fun _ _ => map_zero _
  add_mem' := by
    intro x y a b i z
    rw [map_add,a i z,b i z,zero_add]
  smul_mem' := by
    intro c x a i z
    rw [map_smul,a i z,smul_zero]

lemma Model.closed (q : Fin n → ℝ) : IsClosed (h.keep q : Set E) := by
  change IsClosed {x | ∀ i, q i = 0 → h.S.proj i x = 0}
  simp only [Set.setOf_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_eq (h.S.proj i).continuous continuous_const

instance Model.complete (q : Fin n → ℝ) : CompleteSpace (h.keep q) :=
  (h.closed q).completeSpace_coe

lemma Model.mem {i : Fin n} (b : q i ≠ 0) (x : E) : h.S.proj i x ∈ h.keep q := by
  intro j a
  exact h.S.zero h.scalar h.theory h.rep (by rintro rfl; contradiction) x

lemma Model.eq (b : ∀ i, h.S.proj i x₀ = h.S.proj i y₀) : x₀ = y₀ :=
  (h.S.resolve h.rep h.theory x₀).symm.trans <|
    (sum_congr rfl fun i _ => b i).trans (h.S.resolve h.rep h.theory y₀)

def Model.diagonal (c : Fin n → ℂ) := ∑ i, c i • h.S.proj i

lemma Model.coord (c : Fin n → ℂ) (x : E) (i : Fin n) :
    h.S.proj i (h.diagonal c x) = c i • h.S.proj i x := by
  rw [Model.diagonal,_root_.sum_apply,map_sum,sum_eq_single i]
  · rw [_root_.smul_apply,map_smul,h.S.sq h.scalar h.theory h.rep]
  · intro j _ a
    rw [_root_.smul_apply,map_smul,h.S.zero h.scalar h.theory h.rep (Ne.symm a),smul_zero]
  exact fun b => (b (mem_univ _)).elim

#print axioms Model.closed
#print axioms Model.mem
#print axioms Model.eq
#print axioms Model.coord

end YMCS.Marked.InfiniteBox.Selected

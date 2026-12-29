import SelectedGap

/-!
# Component criteria for the gap and nontrivial time evolution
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

variable (h : Model l r n F ψ R₀)

def Model.sectorGap (i : Fin n) (μ : ℝ) :=
  ∀ x, h.S.proj i x = x → CommonTime.excited F x → CommonTime.sharp F μ x

def Model.moves (i : Fin n) :=
  ∃ x, h.S.proj i x = x ∧ CommonTime.excited F x ∧ x ≠ 0

lemma Model.combine {x y : E} (p : 0 ≤ C)
    (v : ∀ i, ‖h.S.proj i y‖ ≤ C * ‖h.S.proj i x‖) : ‖y‖ ≤ C * ‖x‖ := by
  apply le_of_sq_le_sq _ (mul_nonneg p (norm_nonneg _))
  rw [mul_pow,← h.S.parseval h.scalar h.theory h.rep,
    ← h.S.parseval h.scalar h.theory h.rep x,mul_sum]
  apply sum_le_sum
  intro i _
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (v i) _

lemma Model.retained (a : q j ≠ 0) (b : h.S.proj j x₀ = x₀) : x₀ ∈ h.keep q :=
  b ▸ h.mem a x₀

theorem Model.gaps :
    Gap (h.flow q) μ ↔ ∀ i, q i ≠ 0 → h.sectorGap i μ := by
  constructor
  · intro g i b x c d t
    let y : h.keep q := ⟨x,h.retained b c⟩
    exact g y ((h.excited y).mpr d) t
  intro k x a t
  change ‖F.T t x.val‖ ≤ _ * ‖x.val‖
  refine h.combine (exp_pos _).le fun i => ?_
  rw [← h.S.comm_time h.theory h.rep]
  by_cases b : q i = 0
  · rw [x.property i b,map_zero,norm_zero,mul_zero]
  exact k i b _ (h.S.sq h.scalar h.theory h.rep i _)
    (h.orthogonal ((h.excited x).mp a) i) t

theorem Model.active :
    Active (h.flow q) ↔ ∃ i, q i ≠ 0 ∧ h.moves i := by
  constructor
  · rintro ⟨x,b,c⟩
    obtain ⟨i,z⟩ := h.S.present h.rep h.theory (show x.val ≠ 0 from fun y => c (Subtype.ext y))
    exact ⟨i,fun a => z (x.property i a),_,h.S.sq h.scalar h.theory h.rep i _,
      h.orthogonal ((h.excited x).mp b) i,z⟩
  rintro ⟨i,a,x,b,c,d⟩
  let y : h.keep q := ⟨x,h.retained a b⟩
  exact ⟨y,(h.excited y).mpr c,fun z => d (congrArg Subtype.val z)⟩

#print axioms Model.combine
#print axioms Model.retained
#print axioms Model.gaps
#print axioms Model.active

end YMCS.Marked.InfiniteBox.Selected

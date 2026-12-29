import SelectedTranslation

/-!
# Sector projections commute with the entire spatial action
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

open SpectralPair (deviation Essential)
variable {α : ℝ}

open Space (travel flat Action)
variable {U₀ : Period → E →L[ℂ] E} {γ₀ : ι → Period}

lemma Model.comm (a : Action ψ U₀) (i : Fin n) (u : Period) (x : E) :
    h.S.proj i (U₀ u x) = U₀ u (h.S.proj i x) := by
  suffices (h.S.proj i).comp (U₀ u) = (U₀ u).comp (h.S.proj i) from
    DFunLike.congr_fun this x
  apply ContinuousLinearMap.ext_on h.theory.products.dense
  rintro _ ⟨b,rfl⟩
  apply Multiples.test_ext h.theory
  intro w
  have c : ψ w = U₀ u (ψ (travel w (-u))) := by
    rw [a.2,Space.travel_add,neg_add_cancel,Space.travel_zero]
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,c,
    a.inner h.theory.products,a.2,a.2,
    ← Choice.reflected h.scalar h.theory h.rep,← Choice.reflected h.scalar h.theory h.rep,
    h.slide a]

def Model.spatial (q : Fin n → ℝ) (a : Action ψ U₀) (u : Period) : h.keep q →L[ℂ] h.keep q :=
  (U₀ u).restrict (by
    intro x b i z
    rw [h.comm a,b i z,map_zero])

lemma Model.shift (q : Fin n → ℝ) (a : Action ψ U₀) (u : Period) (x : E) :
    h.spatial q a u (h.prepare q x) = h.prepare q (U₀ u x) := by
  apply Subtype.ext
  apply h.eq
  intro i
  change h.S.proj i (U₀ u (h.prepare q x)) = _
  rw [h.comm a,h.project,map_smul,h.project,h.comm a]

lemma Model.action (q : Fin n → ℝ) (a : Action ψ U₀) :
    Action (h.words q) (h.spatial q a) := by
  refine ⟨fun u => ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_,fun u x => ?_⟩
  · intro x
    rw [one_mul]
    exact a.bound u x
  rw [Model.words,h.shift q a,a.2]
  rfl

lemma Model.strong (q : Fin n → ℝ) (a : Action ψ U₀) (x : h.keep q) :
    Continuous fun u => h.spatial q a u x :=
  (a.strong h.scalar h.theory x.val).subtype_mk _

#print axioms Model.comm
#print axioms Model.shift
#print axioms Model.action
#print axioms Model.strong

end YMCS.Marked.InfiniteBox.Selected

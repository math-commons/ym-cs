import SelectedProducts

/-!
# Strongly continuous transfer on the probability support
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

def Model.flow (q : Fin n → ℝ) : CommonTime.Flow (h.keep q) where
  T t := (F.T t).restrict (by
    intro x b i z
    rw [← h.S.comm_time h.theory h.rep,b i z,map_zero])
  start x := Subtype.ext (F.start x)
  law s t x := Subtype.ext (F.law s t x)
  contract t x := F.contract t x
  symm t x y := F.symm t x y

lemma Model.coe_time (q : Fin n → ℝ) (t : ℝ≥0) (x : h.keep q) :
    ((h.flow q).T t x:E) = F.T t x := rfl

lemma Model.continuous (q : Fin n → ℝ) (x : h.keep q) :
    Continuous fun t => (h.flow q).T t x :=
  (h.theory.continuous x).subtype_mk _

lemma Model.intertwine (q : Fin n → ℝ) (t : ℝ≥0) (x : E) :
    (h.flow q).T t (h.prepare q x) = h.prepare q (F.T t x) := by
  apply Subtype.ext
  apply h.eq
  intro i
  rw [h.coe_time,← h.S.comm_time h.theory h.rep,h.project,map_smul,h.project,
    h.S.comm_time h.theory h.rep]

lemma Model.acts (q : Fin n → ℝ) : Acts (h.words q) (h.flow q).T := by
  refine ⟨fun t => ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    (fun x => by rw [one_mul]; exact (h.flow q).contract t x),fun t x => ?_⟩
  rw [Model.words,h.intertwine,h.theory.shifts.2]
  rfl

lemma Model.generates (a : Probability q) : CommonTime.generates (h.flow q) (h.words q) := by
  apply Submodule.dense_iff_topologicalClosure_eq_top.mp
  refine (h.dense a).mono (Submodule.span_mono ?_)
  rintro _ ⟨x,rfl⟩
  exact ⟨(x,0),(h.flow q).start _⟩

#print axioms Model.coe_time
#print axioms Model.continuous
#print axioms Model.intertwine
#print axioms Model.acts
#print axioms Model.generates

end YMCS.Marked.InfiniteBox.Selected

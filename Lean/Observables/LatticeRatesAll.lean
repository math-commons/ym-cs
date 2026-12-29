import LatticeSharpBase
import RegulatedAll

/-!
# A common spatial threshold for lattice and continuum transfer bounds and all cylinder schedules
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Real
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Cylinder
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

open Discrete (bind_limit from_bind eventually_clear moving_all)
variable {Y₀ : ι → Locations m} {ξ : Locations m} {S : Base}
open ThermalBound (Scalar)
open Discrete (width_tracks scale_tracks scale_eq width_large)
open Five.Exterior.Slab.AlongTime.Lattice (width StrictStart strict_late GridRate)
variable {L₁ R : ℝ} {D₁ : Beam}

def EverySchedule (l : ℕ) (R : ℝ) :=
  ∀ (A B : Beam), R ≤ A.size → R ≤ B.size →
    ∀ N₀, LongTime N₀ → SameCylinder l A B N₀

theorem sharp_everywhere (h : Fast (Stress.rect Z₀) z 1 C μ) (f : Replicas.Profile l Z₀)
    (v : 0 < σ) (g : σ < μ) :
    ∃ R > 0, GridRate l R σ ∧ AllBases l R σ ∧ EverySchedule l R := by
  obtain ⟨ρ,p,q⟩ := exists_between g
  obtain ⟨L,b⟩ := (strict_late h (v.trans p) q).exists
  obtain ⟨sp⟩ := spectra (regular f).trace
  refine ⟨2*L,by linarith [b.1],b.grid f p,strict_bases b f sp v p.le,?_⟩
  intro A B x y N₀ u
  let S : Base := ⟨A.size,B.size,A.pos,B.pos⟩
  have d : L < A.size := by linarith [b.1]
  have e : L < B.size := by linarith [b.1]
  intro m P
  exact arbitrary_simple f sp (sharp_base b f sp (v.trans p) S d e).1 u P

theorem rank_one_rates (s : Scalar l 1) :
    ∃ μ > 0, ∀ σ : ℝ, 0 < σ → σ < μ →
      ∃ R > 0, GridRate l R σ ∧ AllBases l R σ ∧ EverySchedule l R := by
  obtain ⟨_,_,d,μ,f,a,b,v,w⟩ := s
  have : d = 1 := by omega
  subst d
  exact ⟨μ,v,fun _ p q => sharp_everywhere w f p q⟩

#print axioms sharp_everywhere
#print axioms rank_one_rates

end YMCS.Marked.InfiniteBox.Cylinder

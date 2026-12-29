import QuantizedWeight

/-!
# The visible weights form an integer partition of the thermal rank
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Quantized
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Real
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {sites : Fin m → Site N}
variable {P : Plan m}
variable {L : Period} {F : Fin n → Vertex × Fin m}
open ThermalBound (Scalar)
open Five.Exterior
variable {μ C : ℝ}
variable {G : Mesh 1 → Mesh 1}
variable {X : Coordinates m}
variable {D : Plan n} {Y : Coordinates n}

open Space
open scoped NNReal InnerProductSpace
open CommonTime (excited invariant Active Gap)
open Five.Exterior.LimitRank (Fast pref)
variable {F₀ : Period → ℝ} {z : ℝ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {φ : StateWord → E} {A : CommonTime.Flow E}

variable {ι : Type} [Fintype ι] {x y : StateWord}

open CrossTrace (Grid Tests Probe Cross earlyPart latePart duo prob)
variable {u v w₀ : ℕ} {β : ℝ}
variable {W Z : Fin m → StateWord} {M : Grid m}

open FourStrip
open Quantize (Pairs Table)
variable {o : Fin m}

open Multiples (Packet Represents merge merge_rel reorder representation)
variable [CompleteSpace E]
variable {R₀ : E →L[ℂ] E →L[ℂ] E}

open Quantize (pull keep two)
variable {t₀ : Fin n} {U : Fin n → Fin m → ℂ}
variable {V : Fin m → E} {Y₀ : Fin n → E}

open Multiples (Sectors)

theorem partition (f : Replicas.Profile l F₀) (a : Fast (Stress.rect F₀) z d (pref d) μ)
    (b : 0 < d) (v : 0 < μ) (p : Theory l A φ) (e : Represents A φ R₀)
    (S : Sectors A φ R₀ m) :
    ∃ k : Fin m → ℕ, (∑ i, k i) = d ∧ ∀ i, 0 < k i ∧ S.weight i = (k i : ℝ) / d := by
  have s : Scalar l d := ⟨_,_,_,_,f,b,le_rfl,v,a⟩
  choose k h j using multiplicity f a b v p e S
  refine ⟨k,?_,fun i => ⟨h i,?_⟩⟩
  · have y : (↑(∑ i, k i):ℝ) = d := by
      rw [Nat.cast_sum]
      simp_rw [j,← Finset.mul_sum,S.total_weight s p e,mul_one]
    exact_mod_cast y
  rw [eq_div_iff (by positivity : (d:ℝ) ≠ 0),mul_comm,j]

theorem physical (s : Scalar l r) (p : Theory l A φ) :
    ∃ (d : ℕ) (R : E →L[ℂ] E →L[ℂ] E) (m : ℕ) (S : Sectors A φ R m) (k : Fin m → ℕ),
      Scalar l d ∧ Represents A φ R ∧ Module.finrank ℂ (fixedSpace A) = m ∧
      1 ≤ m ∧ m ≤ d ∧ d ≤ r ∧ (∑ i, k i) = d ∧
      (∀ i, 0 < k i ∧ S.weight i = (k i : ℝ) / d) ∧
      (∀ t α, SpectralPair.Approx A t α ↔ ∃ i, S.Occurs i t α) ∧
      (∀ i t α β, S.Occurs i t α → S.Occurs i t β → S.Occurs i t (α*β)) := by
  obtain ⟨_,_,d,_,f,b,u,v,a⟩ := s
  have s : Scalar l d := ⟨_,_,_,_,f,b,le_rfl,v,a⟩
  obtain ⟨R,m,S,e,t,y,q,_,_,i,j⟩ := Multiples.decomposition s p
  obtain ⟨k,g,h⟩ := partition f a b v p e S
  exact ⟨d,R,m,S,k,s,e,t,y,q,u,g,h,i,j⟩

#print axioms partition
#print axioms physical

end YMCS.Marked.InfiniteBox.Quantized

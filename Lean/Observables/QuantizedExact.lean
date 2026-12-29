import QuantizedPartition

/-!
# The least scalar ceiling determines a common denominator for all sector weights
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

lemma least (s : Scalar l r) : ∃ d, d ≤ r ∧ ∀ n, Scalar l n ↔ d ≤ n := by
  have t : ∃ n, Scalar l n := ⟨r,s⟩
  refine ⟨Nat.find t,Nat.find_min' t s,fun n => ⟨Nat.find_min' t,fun h => ?_⟩⟩
  obtain ⟨_,_,_,_,f,b,u,v,a⟩ := Nat.find_spec t
  exact ⟨_,_,_,_,f,b,u.trans h,v,a⟩

theorem exact_rank (s : Scalar l r) (p : Theory l A φ) :
    ∃ (d : ℕ) (R : E →L[ℂ] E →L[ℂ] E) (m : ℕ) (S : Sectors A φ R m) (k : Fin m → ℕ),
      (∀ n, Scalar l n ↔ d ≤ n) ∧ Represents A φ R ∧ Module.finrank ℂ (fixedSpace A) = m ∧
      1 ≤ m ∧ m ≤ d ∧ d ≤ r ∧ (∑ i, k i) = d ∧
      (∀ i, 0 < k i ∧ S.weight i = (k i : ℝ) / d) ∧
      (∀ t α, SpectralPair.Approx A t α ↔ ∃ i, S.Occurs i t α) ∧
      (∀ i t α β, S.Occurs i t α → S.Occurs i t β → S.Occurs i t (α*β)) := by
  obtain ⟨d,v,h⟩ := least s
  obtain ⟨k,R,m,S,n,b,e,u,q,g,w,j,a,z,y⟩ := physical ((h d).mpr le_rfl) p
  have i : k = d := le_antisymm w ((h k).mp b)
  rw [i] at g j a
  exact ⟨d,R,m,S,n,h,e,u,q,g,v,j,a,z,y⟩

theorem sharp_partition (s : ∀ n, Scalar l n ↔ d ≤ n) (p : Theory l A φ)
    (e : Represents A φ R₀) (S : Sectors A φ R₀ m) :
    ∃ k : Fin m → ℕ, (∑ i, k i) = d ∧ ∀ i, 0 < k i ∧ S.weight i = (k i : ℝ) / d := by
  obtain ⟨P,z,j,μ,f,b,u,v,a⟩ := (s d).mpr le_rfl
  have k := (s j).mp ⟨P,z,j,μ,f,b,le_rfl,v,a⟩
  have w := le_antisymm u k
  subst j
  exact partition f a b v p e S

#print axioms least
#print axioms exact_rank
#print axioms sharp_partition

end YMCS.Marked.InfiniteBox.Quantized

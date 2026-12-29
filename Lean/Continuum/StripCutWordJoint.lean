import StripCutWordShared
import StripCutWordVolume
/-! Choose both subsequences once for all widths in a countable list. Each width may contain countably many word probes and unboundedly many lattice factors. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

open LimitRank
namespace Strip
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

namespace Cutoff
variable {W : ℕ → ℕ → ℝ} {φ ψ : ℕ → ℕ} {a : ℝ} {u v : ℕ → ℝ} {μ h : ℝ} {Y : ℕ → ℝ}
namespace Words
open Mixed
open MeasureTheory
open scoped ComplexOrder ComplexConjugate MatrixOrder Classical
open ObservationGrid (Candidate TrueLimit)
variable {g : ℝ} {k : ℤ} {G : Period → ℝ} {α L : ℕ → ℝ}
    {d : ℕ → ℕ} {σ : ℕ → ℕ → ℕ}
    {P : ℕ → ℕ → MatrixEntries} {Z : ℕ → ℝ → Mixed.Table} {E : ℝ → Mixed.Table}
variable {S : Spectrum F} {ρ : FiniteMeasure ℝ}
variable {Q : ℕ → MatrixEntries} {V : Mixed.Table} {τ : ℕ → ℝ} {ι : ℕ → ℕ}
variable {U : Families α R L d}

variable {D : ℕ → ℕ → ℕ} {H : ℕ → ℝ} {W₁ : ∀ j, Families α R L (D j)}

def Joint (g : ℝ) (k : ℤ) (R b : ℝ) :=
  ∀ α : ℕ → ℝ, (∀ i, 0 < α i) → Tendsto α atTop (𝓝[>] 0) →
    ∀ L : ℕ → ℝ, (∀ i, 0 < L i) → Tendsto L atTop atTop →
    ∀ (D : ℕ → ℕ → ℕ) (H : ℕ → ℝ), (∀ j, Width α R (D j) (H j)) →
    ∀ U : ∀ j, Families α R L (D j), ∃ t φ, StrictMono t ∧ StrictMono φ ∧
    ∀ j, ∃ Z E, (∀ i, Local g k (U j) (H j) i t (Z i)) ∧ UnitDiagonal Z L (H j) ∧
       Iter g k (U j) (H j) b (fun _ => t) φ Z E

set_option maxHeartbeats 800000 in
theorem FixedWords.joint {S : Spectrum (box G R)} (v : FixedWords g k G R S)
    (q : 0 < g) (r : 0 < R) (m : 0 < μ) (f : Route (box G R) μ b) :
    Joint g k R b := by
  intro α p e L a l D H w U
  obtain ⟨t,s,x⟩ := v.shared p e r a w U μ
  choose Z P c u y using x
  have z (j : ℕ) := (u j).unit_diagonal p q
  obtain ⟨φ,i,o⟩ := common_outer (Z := Z) fun j => (y j).extract (z j) l m f
  refine ⟨t,φ,s,i,fun j => ?_⟩
  obtain ⟨E,b₀⟩ := o j
  have b₁ := (y j).law (z j) l m f i b₀
  exact ⟨Z j,E,c j,z j,fun _ => s,i,u j,b₀,(y j).reflect b₀ l i m,b₁,b₁.matrix_gap⟩

theorem actual_joint (k : ℤ) (q : 0 < g) (r : 0 < R) : Joint g k R 0 := by
  obtain ⟨G,S,_,_,v⟩ := actual_words k q r
  exact v.joint q r one_pos (Or.inl rfl)

theorem conditional_joint (q : 0 < g) (r : 0 < R) (v : Candidate g k G)
    (j : TrueLimit g k G) {N : ℕ} (w : Result (box G R) N) :
    ∃ μ : ℝ, 0 < μ ∧ Joint g k R μ := by
  obtain ⟨S⟩ := candidate_spectrum v q r
  have y : FixedWords g k G R S :=
    fun _ a e _ _ b l _ _ => fixed_words (any_profile v j a e) a e q r b l S
  obtain ⟨μ,m,f⟩ := countable_result w
  exact ⟨μ,m,y.joint q r m (Or.inr ⟨rfl,f⟩)⟩

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end

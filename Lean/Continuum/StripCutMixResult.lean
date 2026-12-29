import StripCutMixTorus
import StripCutMixGap
import StripCutCriterion
/-! A single family realizes the plane two-point reflection inequalities and a matrix gap under the original five-shape hypotheses. -/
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
namespace Mixed
open MeasureTheory
open scoped ComplexOrder ComplexConjugate MatrixOrder Classical
open ObservationGrid (Candidate TrueLimit)
variable {g : ℝ} {k : ℤ} {G : Period → ℝ} {α L : ℕ → ℝ}
    {U : FamilyTests α R L} {σ : ℕ → ℕ → ℕ}
    {P : ℕ → ℕ → MatrixEntries} {Z : ℕ → ℝ → Table} {E : ℝ → Table}
variable {S : Spectrum F} {ρ : FiniteMeasure ℝ}
variable {Q : ℕ → MatrixEntries} {V : Table} {τ : ℕ → ℝ} {ι : ℕ → ℕ}

def Reflected (g : ℝ) (k : ℤ) (R μ : ℝ) :=
  ∀ α : ℕ → ℝ, (∀ i, 0 < α i) → Tendsto α atTop (𝓝[>] 0) →
    ∀ L : ℕ → ℝ, (∀ i, 0 < L i) → Tendsto L atTop atTop →
    ∀ U : FamilyTests α R L, ∃ σ φ Z E V, Iteration g k U μ σ φ Z E ∧
      Reflection E ∧ MatrixGap E V μ

theorem reflected (q : 0 < g) (r : 0 < R) (v : Candidate g k G)
    (d : TrueLimit g k G) {D : ℕ} (w : Result (box G R) D) :
    ∃ μ : ℝ, 0 < μ ∧ Reflected g k R μ := by
  obtain ⟨S⟩ := candidate_spectrum v q r
  have h : Fixed g k G R S :=
    fun _ a e _ _ h l => fixed_mixed (any_profile v d a e) a e q r h l S
  obtain ⟨μ,m,f⟩ := countable_result w
  refine ⟨μ,m,?_⟩
  intro α p e L a l U
  obtain ⟨σ,Z,P,t,c,u⟩ := h.list p e r a U μ
  obtain ⟨φ,E,s,o⟩ := u.outer l f
  have j := o.spectral u l s f
  obtain ⟨V,x⟩ := j.matrix_gap
  exact ⟨σ,φ,Z,E,V,⟨t,s,c,o,fun _ b => (o.positive u l s b).gram,j⟩,
    o.reflection u l s m,x⟩

open ObservationGrid (slide)
variable {H : ℝ}

theorem raw_mixed (q : 0 < g) (a : 0 < H) (e : 0 < R) (w : Witness g k H R ε r)
    (p : 0 < r) (m : 0 < M) (j : 256*ε*((r:ℝ)+1) ≤ 1) (z : ready r M (6880*ε)) :
    ∃ μ : ℝ, 0 < μ ∧ Reflected g k R μ := by
  obtain ⟨G,v,d,_,_,b⟩ := raw_result k q e a
  have u := b r p M m ε j z w 0
  rw [show slide G 0 = G by funext L; simp [slide]] at u
  exact reflected q e v d u

theorem sharp_mixed (q : 0 < g) (a : 0 < H) (e : 0 < R)
    (w : Witness g k H R ε 1) (j : ε ≤ 1/102400) :
    ∃ μ : ℝ, 0 < μ ∧ Reflected g k R μ := by
  obtain ⟨G,v,d,_,b,_⟩ := raw_result k q e a
  have u := b ε j w 0
  rw [show slide G 0 = G by funext L; simp [slide]] at u
  exact reflected q e v d u

end Mixed

end Cutoff

end Strip

end Exterior
end YMCS.Five
end

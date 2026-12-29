import StripCutWordCommon
/-! Common subsequential plane limits, reflection positivity and nonnegative energies for arbitrarily long bounded lattice words with a common limiting physical width. -/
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

theorem actual_plane_words (k : ℤ) (q : 0 < g) (r : 0 < R) : PlaneWords g k R 0 := by
  obtain ⟨G,S,_,_,v⟩ := actual_words k q r
  intro α p e L a l d h b U
  obtain ⟨σ,Z,P,t,c,u⟩ := v.list p e r a b U 1
  have y := c.unit_diagonal p q
  obtain ⟨φ,E,s,o⟩ := u.free_outer l y one_pos
  have z := u.free_spectral o l s y one_pos
  exact ⟨σ,φ,Z,E,t,s,c,o,u.reflect o l s one_pos,z,z.matrix_gap⟩

open ObservationGrid (slide)
variable {H : ℝ}

theorem raw_words (q : 0 < g) (a : 0 < H) (e : 0 < R) (w : Witness g k H R ε r)
    (p : 0 < r) (m : 0 < M) (j : 256*ε*((r:ℝ)+1) ≤ 1) (z : ready r M (6880*ε)) :
    ∃ μ : ℝ, 0 < μ ∧ PlaneWords g k R μ := by
  obtain ⟨G,v,d,_,_,b⟩ := raw_result k q e a
  have u := b r p M m ε j z w 0
  rw [show slide G 0 = G by funext L; simp [slide]] at u
  exact plane_words q e v d u

theorem sharp_words (q : 0 < g) (a : 0 < H) (e : 0 < R)
    (w : Witness g k H R ε 1) (j : ε ≤ 1/102400) :
    ∃ μ : ℝ, 0 < μ ∧ PlaneWords g k R μ := by
  obtain ⟨G,v,d,_,b,_⟩ := raw_result k q e a
  have u := b ε j w 0
  rw [show slide G 0 = G by funext L; simp [slide]] at u
  exact plane_words q e v d u

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end

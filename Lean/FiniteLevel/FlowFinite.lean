import FlowTriples
/-!
# A finite comparison of signed integrals on a single physical band
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.Flow
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
open FiveBox FiveBox.CapSignal
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong.Eight
open Stencil
variable {N M : Shape} {β x y C δ : ℝ} {k : ℤ} {l n m r j : ℕ} {P : Period → ℝ}

def candidateIndex (k : ℤ) (n m j i : ℕ) : Prop :=
  i ≤ bins n m j ∧ ∀ z ≤ bins n m j,
    edgeAt k n m j i * cubeAt k n m j z ≤
      (edgeAt k n m j z + cubeAt k n m j z / ((j:ℝ)+1)) * cubeAt k n m j i

theorem candidate_iff (k : ℤ) (n m j i : ℕ) :
    candidateIndex k n m j i ↔ eligible k n m j i := by
  unfold candidateIndex eligible
  simp_rw [sample_eq]
  refine and_congr_right fun _ => forall_congr' fun z => forall_congr' fun _ => ?_
  have v := cubeAt_pos k n m j i
  have u := cubeAt_pos k n m j z
  field_simp

def finiteTrial (l r : ℕ) : Prop :=
  let n := ThinDisk.index r
  ∃ m, ∃ᶠ j in atTop, ∃ i, candidateIndex l n m j i ∧
    cubeAt l n m j i ≤ price r * valueAt l n m j i + edgeAt l n m j i / 8

theorem finite_iff (o : 0 < r) : finiteTrial l r ↔ ThermalBound.Scalar l r := by
  rw [← selected_iff o le_rfl]
  unfold selected finiteTrial
  dsimp only
  simp_rw [score_eq,candidate_iff,one_le_div (cubeAt_pos _ _ _ _ _)]

theorem finite_plane (o : 0 < r) (h : finiteTrial l r) : Constructed l :=
  construct ((finite_iff o).mp h)

theorem finite_gap (o : 0 < r) (h : finiteTrial l r) {c : Free.Span}
    (u : LocalPair.signal l c m) : GapAt l r :=
  u.gap ((finite_iff o).mp h)

#print axioms candidate_iff
#print axioms finite_iff
#print axioms finite_plane
#print axioms finite_gap

end YMCS.Marked.FiniteLevel.Flow

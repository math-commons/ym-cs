import SeamClosure
/-!
# Covariance before the temporal Haar integration
For each displacement a change of variables in the temporal link field
is enough. The statement allows arbitrary finite multiplicities.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset

namespace Momentum
open Matrix MeasureTheory Torus.Bridge Torus.Bridge.Strip WilsonSlice
open scoped ComplexOrder MatrixOrder ComplexConjugate Matrix.Norms.Operator
attribute [local instance] mENorm
variable {X G I J : Type} [TopologicalSpace X] [MeasurableSpace X] [Group X]
  [TopologicalSpace G] [Group G] [MeasurableSpace G]
  [Fintype I] [Fintype J] {μ : Measure X} {ν : Measure G} {q n k : ℕ}
  {W : Open X G J ν}
variable (u : Motion q μ J) (T : Gate W I) (m : ℤ)

structure Equivariant (u : Motion q μ J) (W : Open X G J ν) : Prop where
  width : 0 < q
  identity : ∀ x, W.M x * u.spin 0 = W.M x
  transport : ∀ m x, W.M (u.shift m x) * u.spin m = u.spin m * W.M x
  bond : ∀ m, ∃ v : G → G, MeasurePreserving v ν ν ∧ ∀ x y g,
    W.P (u.shift m x) (u.shift m y) (v g) * u.spin m = u.spin m * W.P x y g

variable [BorelSpace G] [CompactSpace G] [IsProbabilityMeasure ν]

omit [Group X] [MeasurableSpace X] in
lemma over_bond (x y : X) :
    Integrable (W.P x y) ν :=
  (show Continuous (W.P x y) from W.p.comp
    (continuous_const.prodMk (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport
      (.of_compactSpace _)

omit [Group X] in
lemma Equivariant.covariant {u : Motion q μ J} (h : Equivariant u W) (T : Gate W I) :
    Covariant u T.Q W.M := by
  refine ⟨h.width,T.cont,W.m,W.positive,h.identity,h.transport,?_⟩
  intro m x y
  obtain ⟨v,e,d⟩ := h.bond m
  have p := over_bond (W:=W) (u.shift m x) (u.shift m y)
  have z := mean_sandwich p (1 : Mat J) (u.spin m)
  have b := mean_sandwich (over_bond (W:=W) x y) (u.spin m) (1 : Mat J)
  have c : Continuous (W.P (u.shift m x) (u.shift m y)) := W.p.comp
    (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have f := (c.matrix_mul (continuous_const (y:=u.spin m))).integrable_of_hasCompactSupport
    (μ:=ν) (.of_compactSpace _)
  simp only [Matrix.one_mul,Matrix.mul_one,T.bond_mean] at z b
  rw [← rearranged e f] at z
  simp_rw [d x y] at z
  exact z.symm.trans b

variable [CompactSpace X] [IsTopologicalGroup X] [IsTopologicalGroup G]
  [BorelSpace X] [SecondCountableTopology X] [SecondCountableTopology G]
  [IsProbabilityMeasure μ] [μ.IsHaarMeasure] [ν.IsHaarMeasure]

def cylinder (u : Motion q μ J) (W : Open X G J ν) (t : ℕ) (m : ℤ) :=
  ∫ a, loop u m W a ∂periodic μ ν (t-1)

theorem Equivariant.transfer {u : Motion q μ J} (h : Equivariant u W)
    {L y : ℕ} {S : Shifts} (p : 0 < L)
    (v : ∀ t, 0 < t → ∀ m, S t q y m = cylinder u W (t*L) m) :
    Transfer L S q y := by
  obtain ⟨D,d,⟨P⟩⟩ := choose_gate W
  have a := h.covariant P
  refine ⟨D,d,inferInstance,transferMatrix u P.Q W.M,a.algebra,?_⟩
  intro t b i
  rw [v t b i,cylinder,closed_trace u P i a,Nat.sub_add_cancel (Nat.mul_pos b p)]

end Momentum

#print axioms Momentum.over_bond
#print axioms Momentum.Equivariant.covariant
#print axioms Momentum.Equivariant.transfer

end FiveBox
end YMCS.Marked.FiniteLevel

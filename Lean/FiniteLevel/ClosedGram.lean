import ClosedTrace
/-!
# A continuous Gram factorization with arbitrary fixed boundary slices
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus

open Finset

namespace SiteCut

open Matrix MeasureTheory
open scoped ComplexConjugate ComplexOrder MatrixOrder
open Torus.Bridge Torus.Bridge.Strip Torus.Bridge.Plane
open WilsonSlice
variable {X G J : Type} [Fintype J] [TopologicalSpace X] [TopologicalSpace G]
  [Group G] [MeasurableSpace G] {ν : Measure G}
  (W : Open X G J ν)

variable {Y : Type} [TopologicalSpace Y]

lemma core_continuous (x : Y → ℕ → X) (v : Y → ℕ → G)
    (a : ∀ i, Continuous fun y => x y i) (b : ∀ i, Continuous fun y => v y i) (n : ℕ) :
    Continuous (fun y => chain W (x y) (v y) n) := by
  induction n with
  | zero => exact W.m.comp (a 0)
  | succ n h =>
    simp only [chain]
    exact ((W.m.comp (a _)).mul (W.p.comp ((a _).prodMk ((a _).prodMk (b _))))).mul h

lemma segment_continuous (x : Y → ℕ → X) (v : Y → ℕ → G)
    (a : ∀ i, Continuous fun y => x y i) (b : ∀ i, Continuous fun y => v y i) (n : ℕ) :
    Continuous (fun y => segment W (x y) (v y) n) := by
  have z := core_continuous W (fun y i => x y (1+i)) (fun y i => v y (1+i))
    (fun _ => a _) (fun _ => b _) n
  exact ((W.p.comp ((a _).prodMk ((a _).prodMk (b _)))).mul z).mul
    (W.p.comp ((a _).prodMk ((a _).prodMk (b _))))

lemma gram {A D : Mat J} (p : A.PosSemidef) (q : D.PosSemidef)
    {T : Y → Mat J} (c : Continuous T) :
    Expansion (fun y x => trace ((T y)ᴴ * D * T x * A)) := by
  obtain ⟨B,b⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp p.nonneg
  obtain ⟨C,d⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp q.nonneg
  rw [star_eq_conjTranspose] at b d
  let R := fun x => C * T x * Bᴴ
  have v : Continuous R := (continuous_const.mul c).mul continuous_const
  refine ⟨J × J,inferInstance,fun j x => R x j.2 j.1,fun _ => v.matrix_elem _ _,?_⟩
  intro y x
  have e : trace ((R y)ᴴ * R x) = trace ((T y)ᴴ * D * T x * A) := by
    rw [b,d]
    unfold R
    rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
      ← Matrix.mul_assoc _ (C*T x) Bᴴ,trace_mul_comm _ Bᴴ,trace_mul_comm _ (Bᴴ*B)]
    simp only [Matrix.mul_assoc]
  dsimp only
  rw [← e,Fintype.sum_prod_type]
  rfl

end SiteCut

#print axioms SiteCut.core_continuous
#print axioms SiteCut.segment_continuous
#print axioms SiteCut.gram

end FiveBox
end YMCS.Marked.FiniteLevel

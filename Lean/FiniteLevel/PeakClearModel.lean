import PeakClearGrowth
/-!
# Uniform comparison boxes and restriction to smaller edits
-/
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped Classical RealInnerProductSpace Matrix.Norms.L2Operator
namespace YMCS.Peak.Lattice
open YMCS.Torus YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Colour YMCS.Peak.Shift
open YMCS.Torus.Prediction
variable {M : Shape} {U : Field M} {o x y : Site M} {i j : Axis} {g f : SU}
variable {h t s r a b c l K G L R m q : ℝ} {n N : ℕ}
variable {u v w z : Colour.Triple} {X Y A B : Block}
variable {F : Axis → Uniform M} {V : Axis → Sections M}
variable {P : (Axis → Uniform M) →ₗ[ℝ] (Axis → Uniform M)} {paths : Axis → List (Tap Axis)}
variable {D E H B₀ : Axis → Uniform M} {δ : ℝ}
variable {J d : ℝ} {W : Field M} {A₀ : Field M → ℝ}
variable {χ : Site M → ℝ} {Y₀ : Field M}

structure Model (P : (Axis → Uniform M) →ₗ[ℝ] (Axis → Uniform M))
    (o : Site M) (h L b c J q : ℝ) (U : Field M) (A₀ : Field M → ℝ) : Prop where
  floor₀ : LocalFloor o h L b c q A₀
  at₀ : Compares P o h L b c J 1 A₀
  atU : Compares P o h L b c J U A₀

lemma Holds.restrict (p : Holds o h L b c U A₀)
    (hh : 0 < h) (a₀ : R ≤ L) (b₀ : r ≤ b) (c₀ : s ≤ c) :
    Holds o h R r s U A₀ :=
  fun W e => p W (e.relax hh a₀ b₀ c₀)

lemma Model.restrict (p : Model P o h L b c J q U A₀)
    (hh : 0 < h) (a₀ : R ≤ L) (b₀ : r ≤ b) (c₀ : s ≤ c) :
    Model P o h R r s J q U A₀ :=
  ⟨fun W e => p.floor₀ W (e.relax hh a₀ b₀ c₀),
    fun W e => p.at₀ W (e.relax hh a₀ b₀ c₀),
    fun W e => p.atU W (e.relax hh a₀ b₀ c₀)⟩

lemma Holds.excludes (p : Holds o h L b c U A₀)
    (hh : 0 < h) (sm : h ≤ 1) (low : h < d)
    (edit : Edit o h L b c U W) (drop : A₀ W + d*h ≤ A₀ U) : False := by
  have e : h^7 ≤ h := pow_le_of_le_one hh.le sm (by decide)
  have z := mul_lt_mul_of_pos_right (e.trans_lt low) hh
  linarith only [p _ edit,drop,z]

#print axioms Holds.restrict
#print axioms Model.restrict
#print axioms Holds.excludes

end YMCS.Peak.Lattice

import PeakLocalRadius
/-!
# A periodic volume bound with no lower bound on the periods
-/
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped Classical RealInnerProductSpace Matrix.Norms.L2Operator
namespace YMCS.Peak.Lattice
open YMCS.Torus YMCS.Torus.Vacuum
open YMCS.Torus.Vacuum.Colour YMCS.Peak.Shift
variable {M : Shape} {h c b r : ℝ} {U : Field M} {x y : Site M} {i j : Axis} {g : SU}
variable {v : Sections M}
variable {V : Axis → Sections M} {δ m : ℝ}
variable {n : ℕ} {t q l : ℝ} {J : Uniform M →ₗ[ℝ] Uniform M} {W : Axis → Uniform M}
open YMCS.Torus.Prediction
variable {F : Axis → Uniform M} {χ ζ : Site M → ℝ} {p : ℝ} {v₀ : Uniform M}
variable {R L s a : ℝ} {ρ : Site M → ℝ} {C : ℝ → Uniform M → ℝ}
variable {A T : Finset (Site M)} {ω : List Axis}
variable {N k u : ℕ}

def decode (o : Site M) (n : ℕ) (z : Axis → Fin (2*n+1)) : Site M :=
  fun i => o i + ((z i).val : ZMod (M i).val) - n

lemma decode_of (o x : Site M) (e : distSteps o x ≤ n) :
    ∃ z : Axis → Fin (2*n+1), decode o n z = x := by
  have b (i : Axis) := (distSteps_le o x i).trans e
  let z : Axis → Fin (2*n+1) := fun i =>
    ⟨((x i-o i).valMinAbs + (n:ℤ)).toNat,by have := b i; omega⟩
  refine ⟨z,?_⟩
  funext i
  have eq : ((z i).val:ℤ) = (x i-o i).valMinAbs + (n:ℤ) := by
    have := b i
    unfold z
    simp only
    omega
  rw [decode,← Int.cast_natCast,eq,Int.cast_add,ZMod.coe_valMinAbs,Int.cast_natCast]
  abel

theorem zone_card (o : Site M) (hh : 0 < h) (hr : h ≤ R) :
    h^3*(zone (radius h o) R).card ≤ (3*R)^3 := by
  let n := ⌊R/h⌋₊
  have sub : zone (radius h o) R ⊆ univ.image (decode o n) := by
    intro y hy
    have a := (mem_filter.mp hy).2
    have z : distSteps o y ≤ n :=
      Nat.le_floor ((le_div_iff₀ hh).mpr a)
    obtain ⟨w,e⟩ := decode_of o y z
    exact mem_image.mpr ⟨w,mem_univ _,e⟩
  have c : (zone (radius h o) R).card ≤ (2*n+1)^3 := by
    refine (card_le_card sub).trans (card_image_le.trans_eq ?_)
    simp [Axis]
  have d : (n:ℝ)*h ≤ R := (le_div_iff₀ hh).mp (Nat.floor_le
    (div_nonneg (hh.le.trans hr) hh.le))
  have c₀ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr c) (by positivity : 0 ≤ h^3)
  push_cast at c₀
  refine c₀.trans ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by linarith only [d,hr]) _

#print axioms zone_card

end YMCS.Peak.Lattice

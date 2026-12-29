import CloverShellLayoutReserve
/-! A difference of two within-cell offsets forces periodic closeness even at the cut. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Bridge.Chart
namespace Unpaired
variable {ι : Type*} {F : Filter ι} {o : ι → Mesh 1}
variable {r i : ℕ} {L : Period} {δ : ℝ}
variable {s m d b j : ℕ} {B C D t u v : ℝ} {f : Probe}
variable {P : Probe → ℕ → ℝ → Prop}

lemma local_near {x y : Site N} {u v : Axis → ℕ} (b : Fine N δ)
    (l : ∀ d, u d ≤ m) (r : ∀ d, v d ≤ m)
    (g : ∀ d, x d + (v d:ZMod (N d).val) = y d + u d) :
    Near ((m:ℝ)*δ) x y := by
  intro d
  have h : ((((x d).val:ℤ) + ((v d:ℤ)-(u d:ℤ)) : ℤ) : ZMod (N d).val) =
      (((y d).val:ℤ) : ZMod (N d).val) := by
    simp only [Int.cast_add,Int.cast_sub,Int.cast_natCast,ZMod.natCast_zmod_val]
    rw [← add_sub_assoc,g,add_sub_cancel_right]
  obtain ⟨k,e⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h
  have z : ((y d).val:ℝ) - ((x d).val + ((v d:ℝ)-(u d:ℝ))) = (N d).val * (k:ℝ) := by
    exact_mod_cast e
  have p : 0 < ((N d).val:ℝ) := by exact_mod_cast (N d).property
  have a : |(v d:ℝ)-(u d:ℝ)| ≤ m := by
    rw [abs_le]
    constructor <;> linarith [(Nat.cast_le (α:=ℝ)).mpr (l d),
      (Nat.cast_le (α:=ℝ)).mpr (r d), Nat.cast_nonneg (α:=ℝ) (u d),Nat.cast_nonneg (α:=ℝ) (v d)]
  refine ⟨k,?_⟩
  have f : posn y d - posn x d - k = ((v d:ℝ)-(u d:ℝ))/(N d).val := by
    unfold posn
    field_simp
    linarith
  rw [f,abs_div,abs_of_pos p]
  exact (div_le_div_of_nonneg_right a p.le).trans
    (by simpa only [mul_one_div] using mul_le_mul_of_nonneg_left (b d) (Nat.cast_nonneg (α:=ℝ) m))

end Unpaired

end YMCS.Marked.Shell
end

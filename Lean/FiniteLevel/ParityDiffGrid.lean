import ParityDiffScale
import SchurBands
/-!
# Scale of each finite difference at a periodic transfer momentum

Use the existing folded radius in each coordinate. One axial shift
changes their sum by at most one, even when it crosses the seam.
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Block.Wilson.Differences
open YMCS.Marked.FiniteLevel.MixedUV.Axial
open YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
open YMCS.Torus
open Bloch
variable {L : ℕ+}

open scoped Fin.NatCast

def translate (n : ℕ) : Equiv.Perm (Grid L) :=
  (Equiv.refl _).prodCongr ((Equiv.refl _).prodCongr (Equiv.addRight (n:Fin L.val)))

def extent (k : Grid L) :=
  Shell.radius k.1 + Shell.radius k.2.1 + Shell.radius k.2.2

lemma translate_zero (k : Grid L) : translate 0 k = k := by
  change (k.1,k.2.1,k.2.2 + (↑(0:ℕ):Fin L.val)) = k
  simp

lemma translate_add (k : Grid L) (a b : ℕ) :
    translate (a+b) k = translate b (translate a k) := by
  change (k.1,k.2.1,k.2.2 + (↑(a+b):Fin L.val)) = (k.1,k.2.1,k.2.2 + (a:Fin L.val) + (b:Fin L.val))
  rw [Nat.cast_add,add_assoc]

lemma radius_one (j : Fin L.val) :
    Shell.radius (j+1) ≤ Shell.radius j + 1 ∧ Shell.radius j ≤ Shell.radius (j+1) + 1 := by
  have e : (j+1).val = (j.val+1)%L.val := by
    change (j.val + 1 % L.val) % L.val = _
    rw [Nat.add_mod_mod]
  unfold Shell.radius
  rw [e]
  have z := j.isLt
  by_cases h : j.val+1 = L.val
  · rw [h,Nat.mod_self]
    omega
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

lemma one_step (k : Grid L) :
    extent (translate 1 k) ≤ extent k + 1 ∧ extent k ≤ extent (translate 1 k) + 1 := by
  have a : translate 1 k = (k.1,k.2.1,k.2.2+1) := by
    change (k.1,k.2.1,k.2.2+(↑(1:ℕ):Fin L.val)) = _
    rw [Nat.cast_one]
  rw [a]
  simp only [extent]
  have := radius_one (L:=L) k.2.2
  omega

theorem shift_extent (k : Grid L) (n : ℕ) :
    extent (translate n k) ≤ extent k + n ∧ extent k ≤ extent (translate n k) + n := by
  induction n with
  | zero => simp [translate_zero]
  | succ n ih =>
    rw [translate_add]
    have := one_step (translate n k)
    omega

structure Sample where
  side : ℕ+
  p : Grid side
  k : Grid side

namespace Sample
def size (i : Sample) := (i.side:ℝ)
def span (i : Sample) := (extent i.k:ℝ) + 1
def scale (i : Sample) := i.span / i.size
def atZ (i : Sample) (n : ℕ) := translate n i.k

lemma size_pos (i : Sample) : 0 < i.size := by unfold size; positivity
lemma span_one (i : Sample) : 1 ≤ i.span := by unfold span; simp
lemma span_pos (i : Sample) : 0 < i.span := zero_lt_one.trans_le i.span_one
lemma scale_pos (i : Sample) : 0 < i.scale := div_pos i.span_pos i.size_pos
lemma rebase (i : Sample) : i.span = i.scale * i.size :=
  (div_mul_cancel₀ _ i.size_pos.ne').symm

lemma scale_bound : Bounded (fun i _ => scale i) := by
  intro n
  refine ⟨4,by norm_num,fun i => ?_⟩
  rw [abs_of_pos i.scale_pos,scale,div_le_iff₀ i.size_pos,span,size]
  have h : extent i.k + 1 ≤ 4 * i.side.val := by
    unfold extent Shell.radius
    have := i.side.prop
    omega
  exact_mod_cast h

lemma atZ_le (i : Sample) (n : ℕ) :
    (extent (i.atZ n):ℝ) ≤ ((n:ℝ)+1) * i.span := by
  have h : (extent (i.atZ n):ℝ) ≤ (extent i.k:ℝ) + n := by
    exact_mod_cast (shift_extent i.k n).1
  unfold span
  nlinarith [show (0:ℝ) ≤ n * (extent i.k:ℝ) by positivity]

end Sample

#print axioms shift_extent
#print axioms Sample.scale_bound
#print axioms Sample.atZ_le
end YMCS.Curvature.Block.Wilson.Differences
end

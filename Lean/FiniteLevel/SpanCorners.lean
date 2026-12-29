import SpanSlack
/-!
# The corner comparison on a physical profile follows from the thin-square test
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.ThinDisk.Bridge
open Torus Torus.ObservationGrid Five Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
variable {p r n m K i j L l : ℕ} {x y t s h d D B R C b ε z : ℝ}
variable {F : Box} {f g : ℝ → ℝ} {X w : ℕ → ℝ}
open Arc FiveBox FiveBox.CapSignal

variable {P : Period → ℝ}

lemma three_of_chain (h : 0 < L) (p : 128*(r+1)^2 ≤ L) (o : 0 < r)
    (a : Chain (Five.box P R 1 1 1) (Five.box P R 1 1 L) (Five.box P R 1 L L)
      (Five.box P R L L L) L (ceiling r)) :
    Corner.Three (Corner.sample (relative P R) R) L (r+1/16) := by
  have q : (1:ℝ) ≤ L := by exact_mod_cast h
  obtain ⟨x,y,z⟩ := a.bounds q (ceiling_nn o)
  have k := slack o p
  rw [Corner.Three,Corner.relative_eq P R h,Corner.relative_eq P R h,Corner.relative_eq P R h]
  simp only [Corner.value,Corner.slope,Corner.sample,FiveBox.vol,Nat.cast_one,one_mul,mul_one]
  refine ⟨(exp_le_exp.mpr x).trans k,?_,?_⟩
  · have e : Five.box P R L L L / (L:ℝ)^3 * L = Five.box P R L L L / (L:ℝ)^2 := by
      field_simp
    rw [e]
    exact (exp_le_exp.mpr y).trans k
  have e : Five.box P R L L L / (L:ℝ)^3 * (L*L:ℝ) = Five.box P R L L L / (L:ℝ) := by
    field_simp
  rw [e]
  exact (exp_le_exp.mpr z).trans k

theorem corner (o : 0 < r) (g : threshold r ≤ n)
    (a : Arc.Short (Five.box P R) r (aspect n / 4)) :
    Corner.Three (Corner.sample (relative P R) R) (Corner.aspect r) (r+1/16) :=
  three_of_chain (Corner.aspect_pos _) (long r) o
    (links a (dominates r) (Corner.aspect_pos _) g)

theorem physical (o : 0 < r) (g : threshold r ≤ n)
    (p : Candidate 1 l P) (b : 0 < R)
    (a : Arc.Short (Five.box P R) r (aspect n / 4)) :
    ThermalBound.Scalar l r := by
  let A : Schedule := ⟨R,2,2,b,le_rfl,by decide⟩
  have v := Corner.measure A p (Corner.aspect_pos r)
  exact Corner.sufficient o le_rfl
    (v.late (Corner.aspect_pos r) (corner o g a) (by linarith)).frequently

#print axioms three_of_chain
#print axioms corner
#print axioms physical
end YMCS.Marked.FiniteLevel.ThinDisk.Bridge

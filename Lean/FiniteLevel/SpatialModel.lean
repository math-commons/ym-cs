import SpatialBoard
/-!
# Polynomial Wilson model on a finite spatial quotient
Only bijectivity of each spatial hop enters the positive transfer.
Neither a rectangular fundamental domain nor orthogonal periods are required.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset

namespace Board
open Matrix MeasureTheory WilsonSlice Torus.Vacuum.Forest.Coupling Torus.Bridge
open scoped ComplexOrder MatrixOrder ComplexConjugate
variable {S J : Type} [Fintype S] [DecidableEq S] [Fintype J]
variable (d : Steps S) {β : ℝ} {φ : ℂ → ℂ} {F : AllMat (Row S) → Mat J}

def model (p : 0 ≤ β) (j : ℕ) (h : Amplifies φ F) :
    Open (Links S) (Line S) J (upright S) where
  M X := (area d β j X : ℂ) • F (slice d X)
  P := temporal src (dst d) β j (fun v => F (turn (colour v⁻¹)))
  m := (Complex.continuous_ofReal.comp (area_cont d β j)).smul (h.smooth.comp (slice_cont d))
  p := by
    have u : Continuous (fun a : Links S × Links S × Line S => a.2.2⁻¹) :=
      (continuous_snd.comp continuous_snd).inv
    have w := (rotate_continuous src (dst d)).comp
      (u.prodMk (continuous_fst.comp continuous_snd))
    have t := h.rotation (rotation_fock (S:=S))
    exact ((bond_continuous β j).comp (continuous_fst.prodMk w)).smul
      ((continuous_matrix t.smooth).comp u)
  positive X := (h.positive _ (slice_pos d X)).smul
    (show (0:ℂ) ≤ (area d β j X : ℂ) from Complex.zero_le_real.mpr (area_pos d p j X).le)
  reflect := temporal_reverse (h.rotation rotation_fock) _ _ _ _
  cut := cleavage _ _ p j (h.rotation rotation_fock)

lemma model_step (p : 0 ≤ β) (j : ℕ) (h : Amplifies φ F)
    (Y X : Links S) (v : Line S) :
    (model d p j h).P Y X v * (model d p j h).M X =
      (tile d β j Y X v * (area d β j X : ℂ)) • F (turn (colour v) * slice d X) := by
  simp only [model,temporal,Torus.Bridge.step,inv_inv,smul_mul_assoc,mul_smul_comm,smul_smul,h.send]
  rw [mul_comm (area d β j X : ℂ)]
  rfl

open Strip Momentum
omit [DecidableEq S] in
lemma ordinary_positive (W : Open (Links S) (Line S) J (upright S))
    {L : ℕ} (p : 0 < L) :
    ShortTrace.PositiveSum (fun n =>
      (∫ a, W.walk a.1 a.2 ∂periodic (sides S) (upright S) (n*L-1)).re) := by
  obtain ⟨I,f,⟨T⟩⟩ := choose_gate W
  have b := T.positive (μ:=sides S)
  let fr := YMCS.StripPrice.Cut.frame b
  refine ⟨I,f,fun i => fr.e i ^ L,fun i => pow_nonneg (fr.nn i) _,?_⟩
  intro n h
  dsimp only
  rw [← T.trace_powers,fr.trace,Complex.ofReal_re,Nat.sub_add_cancel (Nat.mul_pos h p)]
  simp_rw [← pow_mul,Nat.mul_comm L n]

end Board

#print axioms Board.model_step
#print axioms Board.ordinary_positive

end FiveBox
end YMCS.Marked.FiniteLevel

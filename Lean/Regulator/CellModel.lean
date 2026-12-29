import CellFaces
import CellLoop
set_option autoImplicit false
open MeasureTheory Finset Matrix
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus
noncomputable section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {K L : X → X → ℂ}

namespace Bridge
open scoped ComplexOrder MatrixOrder
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]

namespace Plane
open WilsonSlice
variable {N : Shape} {n : ℕ}

open Vacuum.Forest.Coupling
abbrev sides (N : Shape) := Measure.pi (fun _ : Edge N => haar)
abbrev upright (N : Shape) := Measure.pi (fun _ : Base N => haar)

variable {β : ℝ} {φ : ℂ → ℂ} {F : AllMat (Row N) → Mat J}

def model (p : 0 ≤ β) (j : ℕ) (h : Amplifies φ F) :
    Open (Links N) (Line N) J (upright N) where
  M X := (area β j X : ℂ) • F (M X)
  P := temporal src dst β j (fun v => F (turn (colour v⁻¹)))
  m := (Complex.continuous_ofReal.comp (area_cont β j)).smul (h.smooth.comp M_continuous)
  p := by
    have u : Continuous (fun a : Links N × Links N × Line N => a.2.2⁻¹) :=
      (continuous_snd.comp continuous_snd).inv
    have w := (rotate_continuous (src (N := N)) dst).comp
      (u.prodMk (continuous_fst.comp continuous_snd))
    have t := h.rotation (rotation_fock (S := Base N))
    exact ((bond_continuous β j).comp (continuous_fst.prodMk w)).smul
      ((continuous_matrix t.smooth).comp u)
  positive X := (h.positive _ (M_positive X)).smul
    (show (0:ℂ) ≤ (area β j X : ℂ) from Complex.zero_le_real.mpr (area_pos p j X).le)
  reflect := temporal_reverse (h.rotation rotation_fock) _ _ _ _
  cut := cleavage _ _ p j (h.rotation rotation_fock)

lemma model_step (p : 0 ≤ β) (j : ℕ) (h : Amplifies φ F)
    (Y X : Links N) (v : Line N) :
    (model p j h).P Y X v * (model p j h).M X =
      (tile β j Y X v * (area β j X : ℂ)) • F (turn (colour v) * M X) := by
  simp only [model,temporal,step,inv_inv,smul_mul_assoc,mul_smul_comm,smul_smul,h.send]
  rw [mul_comm (area β j X : ℂ)]
  rfl

end Plane

end Bridge

end
end YMCS.Torus

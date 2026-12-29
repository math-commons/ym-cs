import CloverShellVariation
/-! A common finite collection of outgoing links for comparing actual signed clover densities across different tori. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

variable {f h : Field N → ℂ} {L : Period} {t u v : ℝ}
open scoped Classical
variable {S T : Set (Site N)} {D : Field N → ℂ}
variable {B : Fin n → Set (Site N)} {F : Fin n → Field N → ℂ}
variable {δ ρ σ : ℝ} {x y z : Site N} {X : Samples n}
variable {J A : Set (Site N)} {C E : ℝ}
variable {ε : ℝ} {c : Fin n → Site N}
variable {l : Fin n} {b : Fin n → Site M} {w v' : Axis → ℤ}

abbrev Tile := Axis → Fin 7
abbrev Tiles (n : ℕ) := (Fin n × Tile) × Axis → SU

def centerOffset (s : Tile) (i : Axis) : ℤ := (s i).val - (3:ℤ)

def offset (x : Site N) (w : Axis → ℤ) : Site N := fun i => x i + (w i : ZMod (N i).val)

def atlas (c : Fin n → Site N) (p : Fin n × Tile) := offset (c p.1) (centerOffset p.2)

def Wide (N : Shape) := ∀ i, 7 ≤ (N i).val

def Fits (c : Fin n → Site N) := Function.Injective (atlas c)

lemma offset_inj (h : Wide N) (x : Site N) :
    Function.Injective (fun s => offset x (centerOffset s)) := by
  intro s t e
  funext i
  have a := congrFun e i
  simp only [offset,centerOffset,add_right_inj] at a
  have b := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp a
  have d : ((N i).val : ℤ) ∣ ((t i).val:ℤ) - (s i).val := by
    convert b using 1
    ring
  have g := h i
  apply Fin.ext
  by_contra q
  rcases lt_or_gt_of_ne q with a|a
  · have y := Int.le_of_dvd (show 0 < ((t i).val:ℤ) - (s i).val by omega) d
    omega
  have y := Int.le_of_dvd (show 0 < -(((t i).val:ℤ) - (s i).val) by omega)
    (dvd_neg.mpr d)
  omega

lemma offset_zero (x : Site N) : offset x 0 = x := by funext i; simp [offset]

lemma tile_single (h : Wide N) (x : Site N) : Fits (fun _ : Fin 1 => x) := by
  rintro ⟨i,s⟩ ⟨j,t⟩ e
  exact Prod.ext (Subsingleton.elim i j) (offset_inj h x e)

end YMCS.Marked.Shell
end

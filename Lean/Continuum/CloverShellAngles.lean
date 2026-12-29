import CloverShellChord
/-! A link-level displacement bound for each of the six actual clovers on the common reference tile. -/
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
variable {P Q : Tiles n → ℂ} {M₁ : Tiles 1 → ℂ}
variable {G μ : Fin n → Tiles 1 → ℂ}
variable {ι : Type*} {l₀ : Filter ι} {A : ι → Tiles n → ℂ} {e : Tiles n → ℝ}
open YMCS.Five.Exterior.Strip.Cutoff.Words.Band.Event.Density.Wilson (halfTrace half_bounds trace_pair continuous_half)
open Matrix
open scoped MatrixOrder ComplexOrder
variable {H I J' : Torus.Block}

def leaves (W : Tiles 1) (i : Axis) := blades (model 0 W) 0 i
def move (i : Axis) (U V : Tiles 1) := chord (leaves U i) (leaves V i)
def heat (U : Tiles 1) (i : Axis) := plaquettes (leaves U i)
def rate (p : Label) (U V : Tiles 1) :=
  2 * Real.sqrt (move p.1.1 U V * heat U p.1.2) + 2 * Real.sqrt (move p.1.2 U V * heat V p.1.1)

lemma probe_eq (p : Label) (W : Tiles 1) :
    probe p W = (component (leaves W p.1.1) (leaves W p.1.2) : ℂ) := by
  rw [probe,feature,component_eq,Complex.ofReal_one,one_mul]
  rfl

theorem angle_change (p : Label) (U V : Tiles 1) :
    ‖probe p U - probe p V‖ ≤ rate p U V := by
  rw [probe_eq,probe_eq,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact component_change _ _ _ _

lemma leaves_cont (i : Axis) (t : Corners) : Continuous (fun W => leaves W i t) :=
  (leaf_continuous _ _ _ _ _).comp
    ((paste_cont unitTile).comp ((restrict_cont 0).prodMk continuous_const))

lemma heat_cont (i : Axis) : Continuous (fun W => heat W i) :=
  (continuous_finsetSum _ fun t _ =>
    (show Continuous loss from continuous_const.sub continuous_half).comp (leaves_cont i t)).div_const _

lemma move_cont (i : Axis) : Continuous (fun s : Tiles 1 × Tiles 1 => move i s.1 s.2) :=
  (continuous_finsetSum _ fun t _ =>
    (show Continuous loss from continuous_const.sub continuous_half).comp
      (((leaves_cont i t).comp continuous_fst).inv.mul ((leaves_cont i t).comp continuous_snd))).div_const _

lemma rate_cont (p : Label) : Continuous (fun s : Tiles 1 × Tiles 1 => rate p s.1 s.2) :=
  (continuous_const.mul ((move_cont _).mul ((heat_cont _).comp continuous_fst)).sqrt).add
    (continuous_const.mul ((move_cont _).mul ((heat_cont _).comp continuous_snd)).sqrt)

end YMCS.Marked.Shell
end

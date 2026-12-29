import SignedFiveTiledCut
/-! A bounded family of translations covers the periodic seams in every direction. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


open Torus.Bridge
open Real
variable {i s d g a b u : ℕ} {C δ : ℝ}

variable {n w j : ℕ} {B D H E W t : ℝ} {P Q : Probe → ℕ → ℝ → Prop}
variable {M : Shape} {f : Probe} {σ : Perm} {e : Axis}

variable {ι : Type} {x : ι → Index} {u₀ : ι → Probe}

variable {q : Mesh 1} {c l : ℝ}

open Torus.Vacuum.Forest
variable {w₀ : ι → Index}

variable {η : ℝ} {S : Finset (Site N)}

abbrev ColourCode := Axis → Fin 19

def home (x : Site N) (d : Axis) :=
  min ((x d).val/8) (((N d).val-11)/8)

def shade (x : Site N) (d : Axis) : Fin 19 :=
  ⟨(x d).val - 8*home x d,by
    have y := (x d).val_lt
    unfold home
    omega⟩

def tint (N : Shape) (y : ColourCode) : Site N := fun d => ((y d).val : ZMod (N d).val)

lemma rebuild_site (x : Site N) :
    anchorSite N (radius 0) (home x) + tint N (shade x) = x := by
  funext d
  change ((8*home x d:ℕ):ZMod (N d).val) + (((x d).val-8*home x d:ℕ):ZMod (N d).val) = x d
  have a : 8*home x d ≤ (x d).val := by unfold home; omega
  rw [← Nat.cast_add,Nat.add_sub_of_le a,ZMod.natCast_zmod_val]

def BigEnough (N : Shape) := ∀ d, 11 ≤ (N d).val

lemma home_in (h : BigEnough N) (x : Site N) (d : Axis) :
    (radius 0+1)*(home x d+1)+2 < (N d).val := by
  have u := h d
  change 8*(home x d+1)+2 < (N d).val
  unfold home
  omega

lemma home_distinct {x y : Site N} (e : shade x = shade y) (g : home x = home y) : x = y := by
  exact (rebuild_site x).symm.trans (by rw [e,g,rebuild_site])

end YMCS.Marked.Shell.LocalPhase
end

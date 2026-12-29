import DeckSite
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
open Colour Real Comparison
variable {M N : Shape} {F : Field M → ℝ} {B r C c d u D t : ℝ}
variable {W : Laws N} {X Y : Laws M}
variable {f : Test M} {S T A z R : ℝ}
open Prediction Cells Schur.Estimate LatticePaths
variable {l : ℕ+} {s ρ τ : ℝ} {k : ℤ} {n : ℕ}
variable {I J : Laws (fine l M)}
variable {H K γ : ℝ} {M' N' : Shape} {W' : Laws N'} {X' Y' : Laws M'}

open scoped Matrix.Norms.L2Operator
open WilsonFree
namespace Repeated
variable {ε : ℝ} {U : Field M} {V : Field N} {x : Site M} {y : Site N} {m : ℕ}

open YMCS.HighForm

variable (a : Double M N)

theorem Double.roll_prediction (Z : Field (fine l N)) :
    Vacuum.predict l N ((a.finer l).roll Z) = a.roll (Vacuum.predict l N Z) := by
  funext w
  rcases w with ⟨y,i⟩
  have u := ((a.finer l).roll_local Z (Cells.start l y)).agrees (13*l.val)
  rw [a.turn_corner] at u
  exact (u.predicts i).symm

theorem Double.roll_distance (Z : Field (fine l N)) (V : Field N) :
    Vacuum.distance l N ((a.finer l).roll Z) (a.roll V) = Vacuum.distance l N Z V := by
  unfold Vacuum.distance lag
  rw [a.roll_prediction]
  exact sum_congr rfl fun i _ => a.turn.sum_comp
    (fun y => defect (V (y,i) * (Vacuum.predict l N Z (y,i))⁻¹))

theorem Double.roll_kernel (Z : Field (fine l N)) (V : Field N) (s : ℝ) :
    Slice.kernel l N s ((a.finer l).roll Z) (a.roll V) = Slice.kernel l N s Z V := by
  rw [normalized_kernel,normalized_kernel,a.roll_distance]

theorem Double.roll_energy (V : Field N) : Torus.energy (a.roll V) = Torus.energy V := by
  rw [Torus.energy,Torus.energy,← Equiv.sum_comp a.turn (fun x =>
    ∑ i : Axis, (1 - (face V x (i+1) (i+2)).val.trace.re / 2))]
  simp only [face,Double.roll,a.roll_step]

lemma Double.roll_marked (y : Site (fine l N)) (i : Axis) :
    Slice.marked l N ((a.finer l).turn y,i) ↔ Slice.marked l N (y,i) := by
  rw [← a.marked,Double.turn_same,a.marked]

variable (p : Slice.Free l N ≃ Slice.Free l M × Bool) (hp : ∀ i, (p i).1 = a.slot i)
include hp

lemma Double.flip_edge (i : Slice.Free l N) :
    (flip p i).val = ((a.finer l).turn i.val.1,i.val.2) := by
  have h := (a.twins p hp).same i
  change a.slot (flip p i) = a.slot i at h
  have e := Prod.mk.inj (congrArg Subtype.val h)
  exact Prod.ext ((a.finer l).turn_unique e.1 (fun u => flip_other p i
    (Subtype.ext (Prod.ext u e.2)))) e.2

lemma Double.roll_displace (Z : Field (fine l N)) (v : Modes l N) :
    Slice.displace l N ((a.finer l).roll Z) (v ∘ flip p) =
      (a.finer l).roll (Slice.displace l N Z v) := by
  funext i
  rcases i with ⟨x,j⟩
  by_cases e : Slice.marked l N (x,j)
  · simp only [Slice.displace,Double.roll,dif_pos e,dif_pos ((a.roll_marked _ _).mpr e)]
  · have q := mt (a.roll_marked x j).mp e
    have t : flip p ⟨(x,j),e⟩ = ⟨((a.finer l).turn x,j),q⟩ :=
      Subtype.ext (a.flip_edge p hp _)
    simp only [Slice.displace,Double.roll,dif_neg e,dif_neg q,Function.comp_apply,t]

end Repeated

end
end YMCS.Torus.Vacuum.Forest

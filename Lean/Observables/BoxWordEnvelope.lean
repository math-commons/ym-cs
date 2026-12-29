import BoxWordRoom

/-!
# Changing the periods on common physical meshes
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Real
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m}

def Envelope (l : ℕ) (P : Plan m) (a b c : ℕ) (H : ℝ) :=
  ∀ᶠ w in BoxControl.fine, Cap w l P.labels (nodes (dim3 w a b c) w P) H

lemma Envelope.mono (u : Envelope l P a b c H) (p : H ≤ K) :
    Envelope l P a b c K := Eventually.mono u fun _ g T => (g T).trans p

lemma Envelope.cycle (u : Envelope l P a b c H) : Envelope l (spin P) b c a H := by
  filter_upwards [u] with w y
  intro T
  obtain ⟨R,rfl⟩ := (Finite.injective_iff_surjective.mp
    (show Function.Injective (image Board.turn : Finset Vertex → Finset Vertex) from
      image_injective turn_inj)) T
  exact (congrArg norm (rotate_obs l P a b c R w)).le.trans (y R)

lemma Envelope.grow (u : Envelope l P a b c H) (h : Room P c) (v : c < d)
    (p : 0 ≤ H) (t : ∀ᶠ w in BoxControl.fine, toll l a b c d w ≤ K) :
    Envelope l P a b d (K * H) := by
  filter_upwards [u,h.safe,(h.mono v.le).safe,t] with w y g f z
  have e (j) : Together (a:=full w a) (b:=full w b) (r:=cut w c) (t:=cut w d)
      (nodes (dim3 w a b c) w P j) (nodes (dim3 w a b d) w P j) :=
    ⟨rfl,rfl,(g.top a b j).trans (f.top a b j).symm⟩
  exact fun T => ((cap_pad (cut_sum w h.1 v) e (g.margin a b) p y) T).trans
    (mul_le_mul_of_nonneg_right z p)

lemma change_side (u : Cap w l P.labels (nodes (dim3 w a b c) w P) H)
    (h : 0 < c) (v : c ≤ d) (g : Safe P c w) (f : Safe P d w) :
    ‖observation l P a b d {base} w - observation l P a b c {base} w‖^2 ≤
      H * |BoxControl.quoted l a b c d w| := by
  have e (j) := f.top a b j
  unfold observation dim3
  unfold dim3 at e
  rw [← BoxControl.half_eq w h v] at e ⊢
  refine difference (a:=full w a) (b:=full w b) (r:=cut w c) (s:=cut w (2*d-c))
    (fun j => ⟨?_,?_,?_⟩) (g.margin a b) u
  · rfl
  · rfl
  exact (g.top a b j).trans (e j).symm

lemma rotate_base (l : ℕ) (P : Plan m) (a b c : ℕ) (w : Mesh 1) :
    observation l (spin P) b c a {base} w = observation l P a b c {base} w := by
  simpa only [image_singleton,show Board.turn base = base from rfl] using
    rotate_obs l P a b c {base} w

#print axioms Envelope.mono
#print axioms Envelope.cycle
#print axioms Envelope.grow
#print axioms change_side
#print axioms rotate_base

end YMCS.Marked.InfiniteBox

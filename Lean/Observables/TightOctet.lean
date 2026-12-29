import TightAll

/-!
# Near-isometric control of the eight-copy reading
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong
open MeasureTheory
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length priceAt)
open ThermalBound (Scalar)
open Five Five.Exterior
open scoped InnerProductSpace ComplexConjugate ComplexOrder
variable {N : Shape} {r s t l n m : ℕ} {H K J ε : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m} {Z₀ : Period → ℝ} {α C : ℝ}

variable {F G : Field N → ℂ} {β : ℝ} {k : ℤ}
variable {ι : Type} {U : Filter ι} {A : ι → Plan m} {D : ι → ℝ}

variable {u v : ℝ}

open Free
variable {a b c d : ℕ}
open BoxControl (small quoted)
open LimitRank (Fast pref)
variable {z μ : ℝ} {E : ℕ → ℝ}


def Edge (l n : ℕ) (ε : ℝ) :=
  ∀ a b, band n a → band n b →
    ∀ {m : ℕ} {P : Plan m} {H : ℝ}, Room P n → Full l P a b n H →
    Full l P a b (2*n) ((1+ε)*H)

lemma reflected (g : Room P n) (x : Full l P a b n H) (p : 0 ≤ ε)
    (v : ∀ᶠ w in BoxControl.fine, 2*√(toll l a b n (2*n) w *
        |LengthChange.price (beta 1 w.a) l (full w a) (full w b) (cut w n) (cut w (2*n))|) ≤ ε) :
    Full l P a b (2*n) ((1+ε)*H) := by
  have u := g.1
  filter_upwards [x,g.safe,(g.mono (by omega : n ≤ 2*n)).safe,v] with w y j k t
  have e := cut_sum w u (show n < 2*n by omega)
  rw [show 2*n-n=n by omega] at e
  have f (i) : Together (a:=full w a) (b:=full w b) (r:=cut w n) (t:=cut w (2*n))
      (nodes (dim3 w a b n) w P i) (nodes (dim3 w a b (2*n)) w P i) :=
    ⟨rfl,rfl,(j.top a b i).trans (k.top a b i).symm⟩
  have s := reflect_double e f (j.margin a b) (part_front false univ) w l P.labels
  rw [show Board.join (frontPart false univ) (frontPart false univ) = univ from half_full] at s
  unfold toll at t
  rw [show 2*n-n=n by omega] at t
  rw [mul_pow]
  exact s.trans (mul_le_mul ((add_le_add le_rfl t).trans
    (by simpa using pow_le_pow_right₀ (show 1 ≤ 1+ε by linarith) (by decide : 1 ≤ 8)))
    y (norm_nonneg _) (by positivity))

lemma edge_step (e : Edge l n ε) (g : Room P n) (x : Full l P n n n H) :
    Full l P (2*n) (2*n) (2*n) ((1+ε)^3*H) := by
  have i : band n n := ⟨le_rfl,by omega⟩
  have u : band n (2*n) := ⟨by omega,by omega⟩
  have b := e n n i i g x
  have c := e n (2*n) i u g.spin_room b.cycle
  have d := (e (2*n) (2*n) u u g.spin_room.spin_room c.cycle).cycle
  rwa [spin_three,show (1+ε)*((1+ε)*((1+ε)*H))=(1+ε)^3*H by ring] at d

#print axioms reflected
#print axioms edge_step

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong

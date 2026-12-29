import FusionFreeSeed

/-!
# A uniform bound for the reflected octet across one finite jump
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Free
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

variable {a b c d : Span}

def free_toll (l : ℕ) (a b c d : Span) (w : Mesh 1) :=
  Padding.factor (beta 1 w.a) l (slots a.edge w) (slots b.edge w) (c.edge w) (pad c d w) (d.edge w)

lemma finite_toll (f : Replicas.Profile l Z₀) (a b : Span) (v : c.size < d.size) :
    ∃ J : ℝ, 0 < J ∧ ∀ᶠ w in BoxControl.fine, free_toll l a b c d w ≤ J^8 := by
  have t := Stress.panel_limit (Q:=id) (M:=slots a.edge) (J:=slots b.edge)
    f BoxControl.shrinks a.pos b.pos a.reaches b.reaches
  have y := ((t _ c.pos _ c.reaches).add (t _ (sub_pos.mpr v) _ (pad_limit v))).sub
    (t _ d.pos _ d.reaches)
  let K := exp (Stress.rect Z₀ c.size a.size b.size +
    Stress.rect Z₀ (d.size-c.size) a.size b.size - Stress.rect Z₀ d.size a.size b.size)
  have h : Tendsto (free_toll l a b c d) BoxControl.fine (𝓝 K) := by
    apply y.rexp.congr'
    filter_upwards [pad_eq v] with w e
    change exp (Stress.panel w l (slots c.edge w) (slots a.edge w) (slots b.edge w) +
      Stress.panel w l (slots (pad c d) w) (slots a.edge w) (slots b.edge w) -
      Stress.panel w l (slots d.edge w) (slots a.edge w) (slots b.edge w)) = _
    unfold slots
    rw [log_equation _ _ _ _ e,exp_sub,exp_add,
      exp_log (mass_pos (held w) _ _ _ _),exp_log (mass_pos (held w) _ _ _ _),
      exp_log (mass_pos (held w) _ _ _ _)]
    rfl
  have p : 0 < K := exp_pos _
  have q : 1 ≤ K+1 := le_add_of_nonneg_left p.le
  refine ⟨K+1,by positivity,?_⟩
  filter_upwards [h.eventually (gt_mem_nhds (lt_add_one _))] with w e
  exact e.le.trans (by simpa using pow_le_pow_right₀ q (by decide : 1 ≤ 8))

lemma FreeFull.grow (u : FreeFull l P a b c H) (h : Fits P c) (v : c.size < d.size)
    (t : ∀ᶠ w in BoxControl.fine, free_toll l a b c d w ≤ J^8) :
    FreeFull l P a b d (J * H) := by
  filter_upwards [u,h.safe,(h.mono v.le).safe,t,pad_eq v] with w y g f z i
  have e (j) : Together (a:=slots a.edge w) (b:=slots b.edge w) (r:=c.edge w) (t:=d.edge w)
      (nodes (free_dim3 w a b c) w P j) (nodes (free_dim3 w a b d) w P j) :=
    ⟨rfl,rfl,(g.top a b j).trans (f.top a b j).symm⟩
  rw [mul_pow]
  exact (full_pad i e (g.margin a b) w l P.labels).trans
    (mul_le_mul z y (norm_nonneg _) (by positivity))

theorem extension (f : Replicas.Profile l Z₀) (v : c.size < d.size) :
    ∃ J : ℝ, 0 < J ∧ ∀ {m} {P : Plan m} {H}, Fits P c → FreeFull l P c c c H →
      FreeFull l P d d d (J*H) := by
  obtain ⟨j,p,y⟩ := finite_toll f c c v
  obtain ⟨k,q,z⟩ := finite_toll f c d v
  obtain ⟨u,r,a⟩ := finite_toll f d d v
  refine ⟨u*(k*j),by positivity,?_⟩
  intro m P H h g
  have t := (g.grow h v y).cycle
  have b := (t.grow h.spin_room v z).cycle
  have e := (b.grow h.spin_room.spin_room v a).cycle
  simpa only [spin_three,mul_assoc] using e

#print axioms finite_toll
#print axioms FreeFull.grow
#print axioms extension

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Free

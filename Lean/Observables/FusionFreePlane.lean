import FusionFreeGrow

/-!
# Uniform removal of the arbitrary reference cube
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


variable {z : ℂ}

theorem free_uniform (s : Scalar l r) (c : Span) :
    ∃ (C : ℝ) (L : ℕ → ℕ), (∀ k, c.size < length (L k)) ∧ Tendsto L atTop atTop ∧
      ∀ {m : ℕ} {P : Plan m} {H : ℝ}, Valid P → Fits P c → 0 ≤ H → FreeFull l P c c c H →
        ∀ k, dist (InfiniteBox.plane l P) (view l P (L k) (L k) (L k)) ≤ C*(1/2:ℝ)^k*H := by
  obtain ⟨n,o,v⟩ := ((eventually_gt_atTop 0).and (eventual_schedule c)).exists
  obtain ⟨B,L,b,t,e⟩ := uniform s o
  obtain ⟨_,_,_,_,f,_⟩ := s
  obtain ⟨J,p,g⟩ := extension (d:=regular o) f v
  refine ⟨B*J,L,fun k => v.trans_le ?_,t,?_⟩
  · unfold BoxControl.length
    gcongr; exact b k
  intro m P H y q u a k
  refine (e y (q.scheduled o v.le) (mul_nonneg p.le u) (g q a) k).trans_eq ?_
  ring

theorem FreeSeed.plane_complex (h : FreeSeed U l A c D) (s : Scalar l r)
    (u : Tendsto (fun i => (D i:ℂ) * physical l (A i) (cube c)) U (𝓝 z)) :
    Tendsto (fun i => (D i:ℂ) * InfiniteBox.plane l (A i)) U (𝓝 z) := by
  obtain ⟨B,L,b,_,v⟩ := free_uniform s c
  obtain ⟨_,_,_,_,f,_⟩ := s
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  have g := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).const_mul B
  rw [mul_zero] at g
  obtain ⟨k,z⟩ := (g.eventually (gt_mem_nhds (half_pos e))).exists
  filter_upwards [h.ready,Metric.tendsto_nhds.mp (h.scheduled f (b k) u)
    _ (half_pos e)] with i a t
  obtain ⟨y,q,p,a'⟩ := a
  have j := scale_dist p (v y q (inv_pos.mpr p).le a' k)
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add (j.trans_lt z) t).trans_eq (add_halves _))

structure FreeLocal (U : Filter ι) (l : ℕ) (c : Span) (A : ι → Plan m) (D : ι → ℝ) (z : ℂ) : Prop where
  live : z ≠ 0
  small : Tendsto D U (𝓝 0)
  room : ∀ᶠ i in U, Valid (A i) ∧ Fits (A i) c ∧ 0 < D i
  main : Tendsto (fun i => (D i:ℂ) * physical l (A i) (cube c)) U (𝓝 z)
  copies : Tendsto (fun i => (D i)^8 * ‖free_octet l (A i) c‖) U (𝓝 (‖z‖^8))

def free_slack (l : ℕ) (c : Span) (A : ι → Plan m) (D : ι → ℝ) (z : ℂ) (i : ι) :=
  cushion (D i) ‖free_octet l (A i) c‖ ‖z‖

lemma FreeLocal.limit (h : FreeLocal U l c A D z) :
    Tendsto (free_slack l c A D z) U (𝓝 ‖z‖) := by
  have p := norm_pos_iff.mpr h.live
  have q := h.copies.div_const (‖z‖^8)
  have g := (((tendsto_const_nhds (x:=(1:ℝ))).max q).add h.small).const_mul ‖z‖
  rw [div_self (by positivity : ‖z‖^8 ≠ 0),max_self,add_zero,mul_one] at g
  exact g

def free_normalizedScale (l : ℕ) (c : Span) (A : ι → Plan m) (D : ι → ℝ) (z : ℂ) (i : ι) :=
  D i / free_slack l c A D z i

theorem FreeLocal.seed (h : FreeLocal U l c A D z) : FreeSeed U l A c (free_normalizedScale l c A D z) := by
  have q := norm_pos_iff.mpr h.live
  constructor
  · filter_upwards [h.room] with i v
    obtain ⟨a,b,p⟩ := v
    have price := strict p q ‖free_octet l (A i) c‖
    exact ⟨a,b,div_pos p price.1,((free_octet_limit l a b).norm.eventually
      (gt_mem_nhds price.2)).mono fun _ e => e.le⟩
  refine (free_sharp_view (h.room.mono fun _ v => ⟨v.1,v.2.1⟩) _ _).mpr ?_
  have v := h.main.norm.div h.limit q.ne'
  rw [div_self q.ne'] at v
  apply v.congr'
  filter_upwards [h.room] with i e
  simp only [Pi.div_apply,free_normalizedScale,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos e.2.2]
  ring

#print axioms free_uniform
#print axioms FreeSeed.plane_complex
#print axioms FreeLocal.limit
#print axioms FreeLocal.seed

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Free

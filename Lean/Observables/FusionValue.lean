import FusionPhase

/-!
# Transport the full complex coefficient from the source cube to the plane
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.InfiniteBox.FiniteRead.Fusion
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
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K J ε : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m} {Z₀ : Period → ℝ} {α C : ℝ}

variable {F G : Field N → ℂ} {β : ℝ} {k : ℤ}
variable {ι : Type} {U : Filter ι} {A : ι → Plan m} {D : ι → ℝ}

variable {z : ℂ}

lemma value_view (h : ∀ᶠ i in U, Valid (A i) ∧ Room (A i) n) (D : ι → ℝ) (l : ℕ) (z : ℂ) :
    Tendsto (value l A n n n D) (U.curry BoxControl.fine) (𝓝 z) ↔
      Tendsto (fun i => (D i:ℂ) * view l (A i) n n n) U (𝓝 z) := by
  conv_rhs => rw [tendsto_iff_dist_tendsto_zero]
  rw [tendsto_iff_dist_tendsto_zero]
  refine successive ?_
  filter_upwards [h] with i v
  have q := v.2
  have e := view_limit l (inside v.1 q q q) q.1 q.1 q.1
  exact (e.const_mul (D i:ℂ)).dist tendsto_const_nhds

theorem Seed.fixed_complex (h : Seed U l A n D) (f : Replicas.Profile l Z₀) (o : 0 < n)
    (v : n ≤ d) (u : Tendsto (fun i => (D i:ℂ) * view l (A i) n n n) U (𝓝 z)) :
    Tendsto (fun i => (D i:ℂ) * view l (A i) d d d) U (𝓝 z) := by
  have h₀ : Phased U l A n n n D (fun _ => True) z :=
    ⟨h.board,(value_view (h.ready.mono fun _ k => ⟨k.1,k.2.1⟩) _ _ _).mpr u⟩
  have y := o.trans_le v
  have r := h.rooms
  have h₁ := h₀.step (E:=fun x => x 1 = false) f o o o v r (fun _ k => ⟨k,trivial,trivial⟩) rfl
  have h₂ := h₁.step (E:=fun x => x 0 = false ∧ x 1 = false) f o y o v
    (r.mono fun _ k => k.spin_room) (fun _ k => ⟨k.2,k.1,k.1⟩) ⟨rfl,rfl⟩
  have h₃ := h₂.step (E:=fun x => ∀ i, x i = false) f y y o v
    (r.mono fun _ k => k.spin_room.spin_room) (fun _ k => ⟨k 1,⟨k 2,k 0⟩,k 2,k 0⟩) (fun _ => rfl)
  rw [show spin ∘ spin ∘ spin ∘ A = A by funext i; exact spin_three _] at h₃
  exact (value_view (h.ready.mono fun _ k => ⟨k.1,k.2.1.mono v⟩) _ _ _).mp h₃.limit

lemma scale_dist {x : ℝ} {P Q : ℂ} (p : 0 < x) {B : ℝ} (i : dist P Q ≤ B*x⁻¹) :
    dist ((x:ℂ)*P) ((x:ℂ)*Q) ≤ B := by
  rw [dist_eq_norm,← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p,
    ← dist_eq_norm]
  exact (mul_le_mul_of_nonneg_left i p.le).trans_eq (by field_simp)

theorem Seed.plane_complex (h : Seed U l A n D) (s : Scalar l r) (o : 0 < n)
    (u : Tendsto (fun i => (D i:ℂ) * view l (A i) n n n) U (𝓝 z)) :
    Tendsto (fun i => (D i:ℂ) * InfiniteBox.plane l (A i)) U (𝓝 z) := by
  obtain ⟨B,L,b,_,v⟩ := uniform s o
  obtain ⟨_,_,_,_,f,_⟩ := s
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  have g := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).const_mul B
  rw [mul_zero] at g
  obtain ⟨k,z⟩ := (g.eventually (gt_mem_nhds (half_pos e))).exists
  filter_upwards [h.ready,Metric.tendsto_nhds.mp (h.fixed_complex f o (b k) u)
    _ (half_pos e)] with i a t
  obtain ⟨y,q,p,c⟩ := a
  have j := scale_dist p (v y q (inv_pos.mpr p).le c k)
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add (j.trans_lt z) t).trans_eq (add_halves _))

#print axioms value_view
#print axioms Seed.fixed_complex
#print axioms scale_dist
#print axioms Seed.plane_complex

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion

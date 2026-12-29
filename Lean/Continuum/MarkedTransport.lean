import MarkedGrid

/-! A single positive coupling and reference control all varying parameters. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology
namespace YMCS.Marked
open Torus
variable {n : ℕ} {R S g h c : ℝ} {k : ℤ}

abbrev Values := ∀ m : ℕ, (Fin m → Label) → Samples m → ℂ

def Realizes (h : ℝ) (k : ℤ) (S : ℝ) (F : Values) : Prop :=
  ∀ m p, Returns (fieldNode (R := S)) (reading h k p) (separated m) (F m p)

def transport (F : Values) (c R : ℝ) (p : Fin n → Label) (X : Samples n) :=
  assemble c (fun s => F _ (p ∘ slots s) (part c X s))
    (fun i => F 1 (fun _ => p i) (onCube (c*R)))

lemma sample_change (o : Observation R n) (p : Fin n → Label)
    (hh : 0 < h) (hg : 0 < g) (r : Rounding S (o.grid.a * (g/h)))
    (he : r.a = o.grid.a * (g/h)) :
    reading g k p o =
      assemble (g/h)
        (fun s => reading h k (p ∘ slots s) (trimObs o r s))
        (fun i => reading h k (fun _ => p i) (refObs o r)) := by
  have eq : beta h r.a = beta g o.grid.a := by rw [he,beta,beta]; field_simp
  have b : 0 < beta g o.grid.a := by have := o.grid.pos; unfold beta; positivity
  obtain ⟨_,z⟩ := positive_trace k (cube o.grid.ref) (fun _ => o.grid.ref_count) _ b
  have nz : Z (cube o.grid.ref) (beta g o.grid.a) k ≠ 0 := by
    intro e
    rw [e,Complex.zero_re] at z
    exact lt_irrefl _ z
  simp only [reading,trimObs,refObs,eq]
  simp only [he,shift_moment _ _ _ _ _ _ nz]
  exact change_moment _ _ _ _ r.m _ _ (div_pos hg hh)

variable {ι : Type*} {u : Filter ι} {D G : ι → ℝ} {X : Samples n} {F : Values}

theorem moving_fields (v : Realizes h k S F) (hh : 0 < h) (hS : 0 < S)
    (hg : 0 < g) (hR : 0 < R) (hx : X ∈ separated n) (p : Fin n → Label)
    (hG : ∀ i, 0 < G i) (o : ∀ i, Observation (D i) n)
    (z : Tendsto G u (𝓝 g)) (y : Tendsto D u (𝓝 R))
    (a : Tendsto (fun i => (o i).grid.a) u (𝓝 0))
    (l : Tendsto (fun i => sample (o i)) u (𝓝 X)) :
    Tendsto (fun i => reading (G i) k p (o i)) u (𝓝 (transport F (g/h) R p X)) := by
  have hc := div_pos hg hh
  have t := z.div_const h
  let r := fun i => pick hS (mul_pos (o i).grid.pos (div_pos (hG i) hh))
  have hm (s : Finset (Fin n)) :=
    ((v _ (p ∘ slots s)).2 _ (part_live hc hx s)).2.comp
      (trim_limit (r := r) hS a t l s)
  have hv (j : Fin n) :=
    ((v 1 (fun _ => p j)).2 _ (cube_live (mul_pos hc hR))).2.comp
      (cube_limit (r := r) hS a t y)
  refine (assemble_limit t hm hv).congr' ?_
  filter_upwards [fine hS a t r] with i e
  exact (sample_change (k := k) (o i) p hh (hG i) (r i) e).symm

theorem fixed_transfer (hh : 0 < h) (hS : 0 < S) (hg : 0 < g) (hR : 0 < R)
    (v : FixedTorusLimit h k S) : FixedTorusLimit g k R := by
  choose F hv using v.2.2
  refine (Descent.fixed_iff_fields k hR hg).mpr fun m p => ?_
  have w (X : Samples m) (hx : X ∈ separated m) :
      (approach (fieldNode (R := R)) X).NeBot ∧
      Tendsto (reading g k p) (approach (fieldNode (R := R)) X)
        (𝓝 (transport F (g/h) R p X)) := by
    have d : Tendsto fieldNode (approach (fieldNode (R := R)) X) (𝓝 (0,X)) := tendsto_comap
    exact ⟨field_samples hR X hx,
      moving_fields (k := k) (F := F) (G := fun _ => g) (D := fun _ => R)
        hv hh hS hg hR hx p (fun _ => hg) (fun i => i) tendsto_const_nhds tendsto_const_nhds
        d.fst_nhds d.snd_nhds⟩
  exact ⟨_,continuous_returns _ _ _ _ w,w⟩

theorem fixed_iff_unit (k : ℤ) (hg : 0 < g) (hR : 0 < R) :
    FixedTorusLimit g k R ↔ FixedTorusLimit 1 k 1 :=
  ⟨fixed_transfer hg hR one_pos one_pos,fixed_transfer one_pos one_pos hg hR⟩

theorem fixed_iff_unit_fields (k : ℤ) (hg : 0 < g) (hR : 0 < R) :
    FixedTorusLimit g k R ↔ ∃ F, Realizes 1 k 1 F := by
  rw [fixed_iff_unit k hg hR, Descent.fixed_iff_fields k one_pos one_pos]
  constructor
  · intro v
    choose F w using v
    exact ⟨F,w⟩
  rintro ⟨F,v⟩ m p
  exact ⟨F m p,v m p⟩

end YMCS.Marked
end

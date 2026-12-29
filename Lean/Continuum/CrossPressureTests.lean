import CrossFactor

/-!
# Consequences for the two-copy tests in the construction problem

The positive pressure bounds give little-o at the lattice exponents.
The powers needed for compactness remain stronger.
-/

set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Cross.Gram.Board
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart Ward Torus.Bridge.Strip
open YMCS.StripPrice YMCS.StripPrice.Cut


variable {α : Type} {H : Filter α} {w : α → Mesh 1} {L : Period}
variable {n m d : ℕ} {X : Samples n} {S : Finset (Fin n)}
variable {x : Marks w n} {ρ σ : ℝ} {k : ℤ} {j : Axis} {p : Label}
variable {v R : α → ℝ} {δ : ℝ} {q : ℕ}
variable {G : (α → Mesh 1) → Prop}

variable {b : ℝ} {o : Mesh 1}

lemma pole_small (a : Collapse k H v) (f : AtSpacing v w) (h : L ∈ sizes)
    (t : Tendsto w H (approach thermalNode L)) (r : 0 < 1/(q:ℝ))
    (g : ∀ᶠ u in H, PairBox q (w u)) (p : Label) :
    Tendsto (fun u => (w u).a^6 * ‖pairValue k p (w u)‖) H (𝓝 0) := by
  have c : PoleTest k H v (fun u => v u^3) (fun _ => True) :=
    (pole_iff_invisible (B:=fun _ => True) (microscopic_budget k H v)
      (fun _ _ => trivial)).mpr ((collapse_iff ..).mp a)
  have m := (c (p:=p) trivial h r f t).norm
  rw [norm_zero] at m
  refine m.congr' ?_
  filter_upwards [g] with u z
  rw [← centered_diameter k p h r f,centered_scale,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (pow_nonneg (pairAtPole _).grid.pos.le _),
    pair_unchanged k p h r z,pairValue]
  rfl

lemma polar_scale (k : ℤ) (e : PairBox q o) :
    ‖polarIntegral k o‖ / (‖Z o.sides (beta 1 o.a) k‖^2 * o.a^2) =
    (o.a^6 * ‖pairValue k (Cyclic.diag 0) o‖ + o.a^6 * ‖pairValue k mixed01 o‖) / 8 := by
  rw [polar_integral_eq k e,norm_mul,norm_mul,norm_pow,norm_div,norm_pow,Complex.norm_real,
    Real.norm_of_nonneg o.pos.le,Complex.norm_real,Real.norm_of_nonneg (polar_nonneg ..)]
  norm_num
  have a := norm_pos_iff.mpr (partition_ne (beta_pos o).le k o.sides)
  have y := o.pos
  unfold polarSize
  field_simp

theorem polar_small (a : PressureTest k b H v) (f : AtSpacing v w) (h : L ∈ sizes)
    (t : Tendsto w H (approach thermalNode L)) (r : 0 < 1/(q:ℝ))
    (g : ∀ᶠ u in H, PairBox q (w u)) :
    Tendsto (fun u => let o := w u
      ‖polarIntegral k o‖ / (‖Z o.sides (beta 1 o.a) k‖^2 * o.a^2)) H (𝓝 0) := by
  have m := pole_small (collapse_of_pressure a) f h t r g
  have l := ((m (Cyclic.diag 0)).add (m mixed01)).div_const 8
  rw [zero_add,zero_div] at l
  exact l.congr' (g.mono fun _ z => (polar_scale k z).symm)

lemma vertex_small (a : Collapse k H v) (f : AtSpacing v w) (h : L ∈ sizes) (p : Label)
    {d : Axis → ℝ} (q : ∀ i, 0 < d i ∧ d i < 1/2)
    (z : ∀ u, Site (w u).sides) (g : Tendsto w H (approach thermalNode L))
    (l : ∀ i, Tendsto (fun u => ((z u i).val:ℝ)/((w u).sides i).val) H (𝓝 (d i))) :
    Tendsto (fun u => (w u).a^24 * ‖read k p (w u) (z u) univ‖) H (𝓝 0) := by
  let e := (Fintype.equivFin Vertex).symm
  let x : Marks w (Fintype.card Vertex) := ⟨fun u i => site (z u) (e i),fun _ _ _ => 0⟩
  have t : x.Approaches H (vertices L e d) := vertices_limit h e z g l
  have m := (a (by rw [vertex_count]; decide) (vertices_clear h e q) (fun _ => p) f t).norm
  rw [norm_zero] at m
  refine m.congr fun u => ?_
  rw [centered_scale,norm_mul,Complex.norm_real,Real.norm_of_nonneg (pow_nonneg (x.obs u).grid.pos.le _),
    show 3*Fintype.card Vertex = 24 by rw [vertex_count],full_read k p (w u) (z u) e]
  rfl

def CubePressure (k : ℤ) (b : ℝ) :=
  PressureTest k b (𝓝[>] (0:ℝ)) (fun a => (meshFor a).a)

theorem combined_twins (a : CubePressure k b) (r : 0 < ρ) :
    Tendsto (fun t => let o := smallCube ρ t
      ‖twinNumerator k o‖ / (‖Z o.sides (beta 1 o.a) k‖^2 * t^8)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have h : (fun _ : Axis => 4*ρ) ∈ sizes := fun _ => by positivity
  have g (p : Label) : Tendsto (fun t => t^24 * ‖opposite k p (smallCube ρ t)‖)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    refine (vertex_small (collapse_of_pressure a) (w:=smallCube ρ) (fun _ => rfl) h p
      (d:=fun _ => 1/4) (fun _ => by norm_num) (fun t => pole (smallCube ρ t))
      (cube_limit r) (pole_limit h (cube_limit r))).congr' ?_
    filter_upwards [seed_spacing] with t y
    rw [show (smallCube ρ t).a = t from y]
    rfl
  have u := ((g (Cyclic.diag 0)).add (g mixed01)).const_mul (256/4^8)
  rw [zero_add,mul_zero] at u
  refine squeeze_zero' ?_ ?_ u
  · filter_upwards with t
    positivity
  filter_upwards [seed_spacing,self_mem_nhdsWithin] with t y s
  let o := smallCube ρ t
  have j : Interior (pole o) := pole_interior _ _
  have w := (twin_bounds k o j).2
  rw [show o.a = t from y] at w
  have d := norm_ne_zero_iff.mpr (partition_ne (beta_pos o).le k o.sides)
  dsimp only
  rw [twin_norm k o j,mul_div_mul_left _ _ (pow_ne_zero 2 d),← mul_add]
  exact little_eight _ _ _ _ s w

theorem combined_five (a : CubePressure k b) (r : 0 < ρ) :
    Tendsto (fun t => let o := smallCube ρ t
      ‖joint k o‖ / (‖Z o.sides (beta 1 o.a) k‖^5 * t^8)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have h : (fun _ : Axis => 4*ρ) ∈ sizes := fun _ => by positivity
  have g (p : Label) : Tendsto (fun t => t^24 * ‖test k p (smallCube ρ t)‖)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    refine (vertex_small (collapse_of_pressure a) (w:=smallCube ρ) (fun _ => rfl) h p
      (d:=fun _ => 1/8) (fun _ => by norm_num) (fun t => endpoint (smallCube ρ t))
      (cube_limit r) (endpoint_limit h (cube_limit r))).congr' ?_
    filter_upwards [seed_spacing] with t y
    rw [show (smallCube ρ t).a = t from y]
    rfl
  have u := ((g (Cyclic.diag 0)).add (g mixed01)).const_mul (16/4^8)
  rw [zero_add,mul_zero] at u
  refine squeeze_zero' ?_ ?_ u
  · filter_upwards with t
    positivity
  filter_upwards [seed_spacing,self_mem_nhdsWithin] with t y s
  let o := smallCube ρ t
  have j : Interior (endpoint o) := endpoint_interior _ _
  have w := (five_comparison k ρ t).2
  rw [total_eq k t ρ y] at w
  have d := norm_ne_zero_iff.mpr (partition_ne (beta_pos o).le k o.sides)
  dsimp only
  rw [joint_norm k o j,mul_div_mul_left _ _ (pow_ne_zero 5 d),← mul_add]
  exact little_eight _ _ _ _ s w

end YMCS.Marked.XJ.Match.Cross.Gram.Board

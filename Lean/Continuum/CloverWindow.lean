import CloverSamples
/-! A common nonempty sampling filter for any finite set of positive-time marks. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology
namespace YMCS.Marked
open Torus
variable {n : ℕ} {R S g h c : ℝ} {k : ℤ}
open Torus.Rigid
variable {N : Shape} {β : ℝ}
open Half Reversal Bridge.Plane
open scoped ComplexConjugate ComplexOrder
namespace LinkRP
variable {r : ℕ}

structure Window (R : ℝ) (J : Type) where
  grid : Mesh R
  r : ℕ
  even : (grid.sides 2).val = r+1+r+1
  node : J → Site grid.sides
  lift : J → Axis → ℤ
  inside : ∀ j, margin r 2 (node j)

variable {J : Type} {L : Period} {X : J → Axis → ℝ} {m : ℕ}

def points (w : Window R J) :=
  (w.grid.a,lengths w.grid,fun j => lifted (w.node j) (w.lift j),
    fun j => lifted (reflectSite (w.node j)) (w.lift j))

def windows (R : ℝ) (L : Period) (X : J → Axis → ℝ) :=
  comap (points (R := R)) (𝓝 ((0:ℝ),L,X,fun j => turn (X j)))

def inHalf (X : J → Axis → ℝ) := ∀ j, 0 < X j 2 ∧ X j 2 < 1/2

theorem windows_exist [Fintype J] (hR : 0 < R) (hL : L ∈ sizes) (hx : inHalf X) :
    (windows R L X).NeBot := by
  apply Filter.comap_neBot
  intro t ht
  obtain ⟨ε,he,sub⟩ := Metric.mem_nhds_iff.mp ht
  have hs : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ j, 4*δ < X j 2 ∧ X j 2 + 5*δ < 1/2 := by
    rw [eventually_all]
    intro j
    obtain ⟨a,b⟩ := hx j
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds
      (show (0:ℝ) < min (X j 2 / 4) ((1/2-X j 2)/5) by
        apply lt_min <;> linarith))] with δ q
    obtain ⟨c,d⟩ := lt_min_iff.mp q
    constructor <;> linarith
  obtain ⟨δ,hz,hd,he'⟩ := (hs.and ((show ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ from
    self_mem_nhdsWithin).and (show ∀ᶠ δ in 𝓝[>] (0:ℝ), δ < ε/2 from
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos he))))).exists
  obtain ⟨b,r,e,ha,hb,hn⟩ := even_grid hR hL hd
  choose x u hx' using fun j => approximate hd e hn (X j) (hz j)
  let w : Window R J := ⟨b,r,e,x,u,fun j => (hx' j).1⟩
  refine ⟨w,sub ?_⟩
  rw [Metric.mem_ball,points,Prod.dist_eq,Real.dist_eq,sub_zero,Prod.dist_eq,Prod.dist_eq]
  have s : δ < ε := by linarith
  refine max_lt ((abs_of_pos b.pos).trans_lt (ha.trans s)) (max_lt (hb.trans s) (max_lt
    ((dist_pi_lt_iff he).mpr fun j => (hx' j).2.1.trans s)
    ((dist_pi_lt_iff he).mpr fun j => (hx' j).2.2.trans (by linarith))))

def observe (f : Fin n → J) (g : Fin m → J) (w : Window R J) : Observation R (n+m) :=
  ⟨w.grid,Fin.append (w.node ∘ f) (reflectSite ∘ w.node ∘ g),
    Fin.append (w.lift ∘ f) (w.lift ∘ g)⟩

def joined (L : Period) (X : J → Axis → ℝ) (f : Fin n → J) (g : Fin m → J) : Samples (n+m) :=
  (L,Fin.append (X ∘ f) (turn ∘ X ∘ g))

theorem observe_tendsto (f : Fin n → J) (g : Fin m → J) :
    Tendsto (observe f g) (windows R L X) (approach fieldNode (joined L X f g)) := by
  have h : Tendsto points (windows R L X) (𝓝 ((0:ℝ),L,X,fun j => turn (X j))) := tendsto_comap
  apply tendsto_comap_iff.mpr
  refine h.fst_nhds.prodMk_nhds (h.snd_nhds.fst_nhds.prodMk_nhds ?_)
  apply tendsto_pi_nhds.mpr
  intro j
  cases j using Fin.addCases with
  | left i =>
    simp only [Function.comp_def,observe,Fin.append_left]
    exact tendsto_pi_nhds.mp h.snd_nhds.snd_nhds.fst_nhds (f i)
  | right i =>
    simp only [Function.comp_def,observe,Fin.append_right]
    exact tendsto_pi_nhds.mp h.snd_nhds.snd_nhds.snd_nhds (g i)

end LinkRP

end YMCS.Marked
end

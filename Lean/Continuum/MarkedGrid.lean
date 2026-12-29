import MarkedChange

/-! Transport observations and reference-cube readings along arbitrary filters. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology
namespace YMCS.Marked
open Torus
variable {n : ℕ} {R S g h c : ℝ} {k : ℤ}

structure Rounding (S b : ℝ) where
  a : ℝ
  positive : 0 < a
  m : ℕ+
  hm : 2 ≤ m.val
  near : |a * m.val - S| ≤ a/2
  exact_small : 2*b ≤ S → a = b

def pick (hS : 0 < S) {b : ℝ} (hb : 0 < b) : Rounding S b := by
  classical
  by_cases e : 2*b ≤ S
  · have d := Torus.count hb (B := 2) (L := S) (by simpa using e) le_rfl
    exact ⟨b,hb,d.choose,d.choose_spec.1,d.choose_spec.2,fun _ => rfl⟩
  exact ⟨S/2,half_pos hS,⟨2,by decide⟩,le_rfl,by
    change |S / 2 * ((2:ℕ):ℝ) - S| ≤ S / 2 / 2
    norm_num
    positivity,fun t => (e t).elim⟩

def trimObs (o : Observation R n) {b : ℝ} (r : Rounding S b)
    (s : Finset (Fin n)) : Observation S (Fintype.card s) :=
  ⟨⟨r.a,r.positive,o.grid.sides,o.grid.counts,r.m,r.hm,r.near⟩,
    o.node ∘ slots s,o.turns ∘ slots s⟩

def refObs (o : Observation R n) {b : ℝ} (r : Rounding S b) : Observation S 1 :=
  ⟨⟨r.a,r.positive,cube o.grid.ref,fun _ => o.grid.ref_count,r.m,r.hm,r.near⟩,
    fun _ => 0,fun _ _ => 0⟩

def part (c : ℝ) (X : Samples n) (s : Finset (Fin n)) : Samples (Fintype.card s) :=
  (Descent.dilate c X.1, X.2 ∘ slots s)

def onCube (d : ℝ) : Samples 1 := (fun _ => d,fun _ _ => 0)

lemma part_live (hc : 0 < c) {X : Samples n} (hx : X ∈ separated n)
    (s : Finset (Fin n)) : part c X s ∈ separated _ :=
  ⟨fun i => mul_pos hc (hx.1 i),fun _ _ e => hx.2 _ _ ((slots s).injective.ne e)⟩

lemma cube_live (hc : 0 < c) : onCube c ∈ separated 1 :=
  ⟨fun _ => hc,fun i j e => (e (Subsingleton.elim i j)).elim⟩

variable {ι : Type*} {u : Filter ι} {D C : ι → ℝ} {X : Samples n}
    {o : ∀ i, Observation (D i) n}
    {r : ∀ i, Rounding S ((o i).grid.a * C i)}

theorem fine (hS : 0 < S) (ha : Tendsto (fun i => (o i).grid.a) u (𝓝 0))
    (hc : Tendsto C u (𝓝 c)) (r : ∀ i, Rounding S ((o i).grid.a * C i)) :
    (fun i => (r i).a) =ᶠ[u] (fun i => (o i).grid.a * C i) := by
  have a : Tendsto (fun i => 2*((o i).grid.a*C i)) u (𝓝 0) := by
    simpa using (ha.mul hc).const_mul 2
  filter_upwards [a.eventually (gt_mem_nhds hS)] with i e
  exact (r i).exact_small (le_of_lt e)

theorem trim_limit (hS : 0 < S) (ha : Tendsto (fun i => (o i).grid.a) u (𝓝 0))
    (hc : Tendsto C u (𝓝 c)) (hx : Tendsto (fun i => sample (o i)) u (𝓝 X))
    (s : Finset (Fin n)) :
    Tendsto (fun i => trimObs (o i) (r i) s) u (approach fieldNode (part c X s)) := by
  have e := fine hS ha hc r
  have a : Tendsto (fun i => (r i).a) u (𝓝 0) :=
    Tendsto.congr' e.symm (by simpa using ha.mul hc)
  apply tendsto_comap_iff.mpr
  refine a.prodMk_nhds (Tendsto.prodMk_nhds ?_ ?_)
  · refine tendsto_pi_nhds.mpr fun j => (hc.mul (tendsto_pi_nhds.mp hx.fst_nhds j)).congr' ?_
    filter_upwards [e] with i v
    change C i * ((o i).grid.a * ((o i).grid.sides j).val) =
      (r i).a * ((o i).grid.sides j).val
    rw [v]
    ring
  exact tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mp hx.snd_nhds (slots s j)

theorem cube_limit (hS : 0 < S) (ha : Tendsto (fun i => (o i).grid.a) u (𝓝 0))
    (hc : Tendsto C u (𝓝 c)) (hd : Tendsto D u (𝓝 R)) :
    Tendsto (fun i => refObs (o i) (r i)) u (approach fieldNode (onCube (c*R))) := by
  have e := fine hS ha hc r
  have a : Tendsto (fun i => (r i).a) u (𝓝 0) :=
    Tendsto.congr' e.symm (by simpa using ha.mul hc)
  have w : Tendsto (fun i => (o i).grid.a/2) u (𝓝 0) := by simpa using ha.div_const 2
  have l : Tendsto (fun i => (o i).grid.a * (o i).grid.ref.val) u (𝓝 R) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun i => D i-(o i).grid.a/2) (h := fun i => D i+(o i).grid.a/2)
      (by simpa using hd.sub w) (by simpa using hd.add w) (fun i => ?_) (fun i => ?_)
    · linarith only [(abs_le.mp (o i).grid.nearest).1]
    linarith only [(abs_le.mp (o i).grid.nearest).2]
  apply tendsto_comap_iff.mpr
  refine a.prodMk_nhds (Tendsto.prodMk_nhds ?_ ?_)
  · refine tendsto_pi_nhds.mpr fun j => (hc.mul l).congr' ?_
    filter_upwards [e] with i v
    change C i * ((o i).grid.a * (o i).grid.ref.val) = (r i).a * (o i).grid.ref.val
    rw [v]
    ring
  exact tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun d =>
    tendsto_const_nhds.congr fun i => by simp [refObs]

end YMCS.Marked
end

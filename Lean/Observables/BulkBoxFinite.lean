import BulkBoxWedge

/-!
# Fixed physical cubes along any refining family of legal reference meshes
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.AlongTime.Pressure
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
open YMCS.Marked InfiniteBox
variable {F : Box} {x y z t s K L R ε α μ a b u v w B C : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {l d : ℕ} {S : ℝ}
variable {X Y A : ℕ → ℝ} {f : ℝ → ℝ}
variable {sp : Spectrum F} {V : Spectrum (Stress.rect P)}
variable {Q : Period → ℝ} {r m j N : ℕ} {τ : ℝ}
variable {ι I : Type*} [LinearOrder I] {J : Filter ι} {v₀ : I → ℝ} {D : I → I → I → ℝ}
variable {a₀ t₀ t₁ t₂ t₃ x₀ y₀ x₁ y₁ : I}
variable {β : ℝ}

variable {q : Mesh S} {G : ι → Mesh S} {M : ι → ℕ} {α₀ : Axis}
open Torus.Bridge.Chart (dim)

def retile (q : Mesh S) (n : ℕ) : Mesh S :=
  ⟨q.a,q.pos,fun _ => ⟨max 2 n,by omega⟩,fun _ => le_max_left _ _,q.ref,q.ref_count,q.nearest⟩

lemma retile_dimension (q : Mesh S) (a : 2 ≤ n) (i : Axis) :
    size (retile q n) i = n := max_eq_right a

lemma retile_eq (p : 0 < g) (k : ℤ) (q : Mesh S) (a : 2 ≤ n) :
    observed g k (retile q n) = calibrated g k q n n n := by
  rw [per_volume p]
  simp only [retile_dimension q a]
  rfl

lemma follows (v : Tendsto (fun i => (G i).a) J (𝓝 0)) (u : 0 < L)
    (h : Stress.tracks (fun i => (G i).a) J M L) :
    Tendsto (fun i => retile (G i) (M i)) J (base S L) := by
  apply tendsto_comap_iff.mpr
  refine v.prodMk_nhds (tendsto_pi_nhds.mpr fun j => ?_)
  have d : cell L L L j = L := by fin_cases j <;> rfl
  rw [d]
  refine (show Tendsto (fun i => (G i).a * M i) J _ from h).congr' ?_
  filter_upwards [Stress.many v h u 2] with i e
  exact congrArg (fun n : ℕ => (G i).a * n) (retile_dimension (G i) e j).symm

lemma observed_limit (p : 0 < g) (a : Candidate g k P) (s : 0 < S) (u : 0 < L)
    (h : Tendsto G J (base S L)) :
    Tendsto (fun i => observed g k (G i)) J
      (𝓝 (dens (Stress.rect (relative P S)) L L L)) := by
  have v : Tendsto thermalNode (base S L) (𝓝 (0,cell L L L)) := tendsto_comap
  have y := (v.snd_nhds.comp h)
  have b (j : Axis) : Tendsto (fun i => lengths (G i) j) J (𝓝 L) := by
    have e := tendsto_pi_nhds.mp y j
    change Tendsto (fun i => lengths (G i) j) J (𝓝 (cell L L L j)) at e
    rw [show cell L L L j = L by fin_cases j <;> rfl] at e
    exact e
  exact (mesh_log p a s (cell_live u u u) h).div (((b 2).mul (b 0)).mul (b 1))
    (by positivity : L*L*L ≠ 0)

theorem calibrated_limit (p : 0 < g) (a : Candidate g k P) (s : 0 < S)
    (v : Tendsto (fun i => (G i).a) J (𝓝 0)) (u : 0 < L)
    (h : Stress.tracks (fun i => (G i).a) J M L) :
    Tendsto (fun i => calibrated g k (G i) (M i) (M i) (M i)) J
      (𝓝 (dens (Stress.rect (relative P S)) L L L)) :=
  (observed_limit p a s u (follows v u h)).congr' ((Stress.many v h u 2).mono
    fun i e => retile_eq p k (G i) e)

#print axioms retile_dimension
#print axioms retile_eq
#print axioms follows
#print axioms observed_limit
#print axioms calibrated_limit

end YMCS.Five.Exterior.Slab.AlongTime.Pressure

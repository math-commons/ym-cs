import CountsPhysical

/-!
# One mesh threshold for all boxes, all orientations and all local observables
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Counts
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
open YMCS.Marked
open Slab.AlongTime
open Slab.AlongTime.Lattice (density_bounds)
open Stress (TwoStep leafLog bareList bare_valid unitWeight normalize_sum)
variable {β ε α B C L R η μ z M : ℝ} {k : ℤ} {l d : ℕ}
variable {n j m t s x y a b c i r h K : ℕ}
variable {X D Y : ℕ → ℝ} {P : Period → ℝ} {q : Mesh 1}
variable {ι : Type*} {φ : Filter ι} {G : ι → Mesh 1}
variable {N H J : ι → ℕ} {U : Ultrafilter ι} {σ V W : ℝ}
open Torus.Bridge.Chart (dim)
open Torus.Vacuum.Forest (count)

open InfiniteBox.Discrete (initial width_tracks)
open Corner (lengthOf)

lemma length_eq (s : ℕ) : lengthOf s = Lattice.width s := by
  unfold Corner.lengthOf Lattice.width LengthChange.side
  omega

lemma Start.pos (h : Start k d σ L) : 0 < L := by
  obtain ⟨_,_,_,_,_,_,a,_⟩ := h
  exact a.1

lemma Start.begins (h : Start k d σ L) (u : Tendsto (fun i => (G i).a) φ (𝓝 0)) :
    ∀ᶠ i in φ, Ready (beta 1 (G i).a) k d (lengthOf (initial G L i)) (σ*(G i).a) := by
  simp_rw [length_eq]
  exact h.ready u (width_tracks u h.pos)

theorem Start.fine (h : Start k d σ L) :
    ∃ δ > 0, ∀ w : Mesh 1, w.a < δ →
      Ready (beta 1 w.a) k d (lengthOf (initial id L w)) (σ*w.a) ∧
        w.a*lengthOf (initial id L w) ≤ 2*L := by
  have v : Tendsto (fun w : Mesh 1 => w.a) (comap Mesh.a (𝓝 0)) (𝓝 0) := tendsto_comap
  have e : Tendsto (fun w => w.a*(lengthOf (initial id L w):ℝ)) (comap Mesh.a (𝓝 0)) (𝓝 L) := by
    simp_rw [length_eq]
    exact width_tracks (G:=id) v h.pos
  have g := eventually_comap.mp ((h.begins (G:=id) v).and
    (e.eventually_le_const (show L < 2*L by linarith [h.pos])))
  obtain ⟨δ,d,e⟩ := Metric.eventually_nhds_iff.mp g
  refine ⟨δ,d,fun w u => ?_⟩
  exact e (by simpa only [Real.dist_eq,sub_zero,abs_of_pos w.pos] using u :
    dist w.a 0 < δ) w rfl

theorem uniform_gap (p : ThermalBound.Scalar l r) :
    ∃ d σ R δ, 0 < d ∧ d ≤ r ∧ 0 < σ ∧ 0 < R ∧ 0 < δ ∧
      ∀ w : Mesh 1, w.a < δ → ∀ x y : ℕ, R ≤ w.a*x → R ≤ w.a*y →
        ∀ j, d ≤ j → unitWeight (bareList l (beta 1 w.a) x y) j ≤ exp (-σ*w.a) := by
  obtain ⟨d,σ,i,j,k,a⟩ := physical p
  obtain ⟨L,v⟩ := a.exists
  obtain ⟨δ,z,g⟩ := v.fine
  refine ⟨d,σ,2*L,δ,i,j,k,mul_pos (by norm_num) v.pos,z,?_⟩
  intro w b x y c e m f
  obtain ⟨u,o⟩ := g w b
  rw [neg_mul]
  exact u.gap (Nat.cast_le.mp ((mul_le_mul_iff_right₀ w.pos).mp (o.trans c)))
    (Nat.cast_le.mp ((mul_le_mul_iff_right₀ w.pos).mp (o.trans e))) f

#print axioms length_eq
#print axioms Start.pos
#print axioms Start.begins
#print axioms Start.fine
#print axioms uniform_gap

end YMCS.Five.Exterior.Counts

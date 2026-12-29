import CountsCompact

/-!
# Start the exterior iteration on every mesh in every sufficiently fine family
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

lemma bad (h : ¬ Covers β k d n n ε) :
    ∃ x y, x ∈ Window d n ∧ y ∈ Window d n ∧ ε < score β k d n x y := by
  unfold Covers at h
  push Not at h
  obtain ⟨x,hx,y,hy,e⟩ := h
  exact ⟨x,y,hx,hy,e⟩

theorem Accurate.uniform (h : Accurate P d L ε z) (f : Replicas.Profile k P)
    (u : Tendsto (fun i => (G i).a) φ (𝓝 0))
    (t : Stress.tracks (fun i => (G i).a) φ N L)
    (v : 0 < d) (e : 0 ≤ ε) (c : ε ≤ 1/2) (w : factor d*ε < 1) :
    ∀ᶠ i in φ, Covers (beta 1 (G i).a) k d (N i) (N i) (factor d*ε) := by
  by_contra a
  obtain ⟨U,g,q⟩ := failure a
  choose! H J b using fun i (a : ¬ Covers (beta 1 (G i).a) k d (N i) (N i) (factor d*ε)) =>
    bad a
  have r : Stress.tracks (fun i => (G i).a) (U:Filter ι) N L :=
    (show Tendsto _ φ _ from t).mono_left g
  obtain ⟨V,v₁,v₂⟩ := extract (H:=H) (j:=2*size d) r (q.mono fun i j => (b i j).1)
  obtain ⟨W,w₁,w₂⟩ := extract (H:=J) (j:=2*size d) r (q.mono fun i j => (b i j).2.1)
  have m := u.mono_left g
  obtain ⟨i,j,p,r'⟩ := (q.and ((Stress.many m r h.1 2).and
    (h.read f m v₁ w₁ r v₂ w₂))).exists
  exact (b i j).2.2.not_ge (from_readings _ v p e c w r')

lemma budget_limit (t : Stress.tracks (fun i => (G i).a) φ N L) (d : ℕ) (σ : ℝ) :
    Tendsto (fun i => budget d (σ*(G i).a) (N i)) φ
      (𝓝 (exp (-(d:ℝ)*σ*L)/fee d^4)) := by
  unfold Stress.tracks at t
  refine (((t.const_mul (-(d:ℝ)*σ)).rexp).div_const (fee d^4)).congr fun i => ?_
  rw [budget]
  congr 2
  ring

#print axioms bad
#print axioms Accurate.uniform
#print axioms budget_limit

end YMCS.Five.Exterior.Counts

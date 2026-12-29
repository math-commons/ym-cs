import CloverShellGain
/-! The absolute moment gain holds for the uncut signed product on the entire approach filter, uniformly in the labels and sites. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Vacuum Torus.Vacuum.Forest Torus.Vacuum.Comparison
variable {w : Field N → ℝ} {C D t u z B : ℝ} {L : Period} {x : Site N}
variable {ι : Type*} {l : Filter ι} {r : ι → Mesh 1}
variable {F H : Field N → ℂ} {s α A : ℝ} {m : ℕ}

def readingPrice (k : ℤ) (B α A : ℝ) (n : ℕ) (r : Mesh 1) :=
  let b := beta 1 r.a
  r.a/4 + headPrice r.sides r.a b k B *
    otherPrice r.sides (threshold k α A n r) r.a b k B ^ (n-1)

theorem full_gain (k : ℤ) :
    ∃ B α A : ℝ, 0 < B ∧ 0 < α ∧ 0 ≤ A ∧ ∀ L ∈ sizes,
      ∀ᶠ r : Mesh 1 in approach thermalNode L, ∀ n : ℕ, 1 ≤ n →
        ∀ (p : Fin n → Label) (x : Fin n → Site r.sides),
          ‖expectation (beta 1 r.a) k (array r.a k p x x)‖ ≤ readingPrice k B α A n r := by
  obtain ⟨B,g,q⟩ := tight k
  obtain ⟨m,_,α,A,y,z,v⟩ := tails k
  refine ⟨B,α,A,g,y,z,fun L h => ?_⟩
  have t : Tendsto thermalNode (approach (thermalNode (R:=1)) L) (𝓝 (0,L)) := tendsto_comap
  have a : Tendsto (fun r : Mesh 1 => r.a) (approach thermalNode L) (𝓝 0) := t.fst_nhds
  filter_upwards [q L h,moving_error (r:=id) v y z a h t.snd_nhds,wide_eventually h,
    (large_beta (r:=id) a).eventually (eventually_ge_atTop 1)] with r b d w f n j p x
  have c := d n r.sides (fun i => le_trans (by decide : 4 ≤ 7) (w i)) p x x
  have t₀ := (beta_pos r).le
  have u : 0 ≤ threshold k α A n r := cutoff_nonneg y z n (ratio_one_le t₀ _ _) f
  exact (norm_le_norm_sub_add _ _).trans (add_le_add c
    (retained_gain r.pos t₀ b.1 u g.le ⟨0,j⟩ x p))

theorem moving_gain (k : ℤ) :
    ∃ B α A : ℝ, 0 < B ∧ 0 < α ∧ 0 ≤ A ∧
      ∀ n : ℕ, 1 ≤ n → ∀ X ∈ separated n, ∀ᶠ o : Observation 1 n in approach fieldNode X,
        ∀ p : Fin n → Label, ‖localRead k p o‖ ≤ readingPrice k B α A n o.grid := by
  obtain ⟨B,α,A,g,y,z,q⟩ := full_gain k
  refine ⟨B,α,A,g,y,z,fun n j X h => ?_⟩
  filter_upwards [(grid_tends X).eventually (q _ h.1)] with o b p
  exact b n j p o.node

end YMCS.Marked.Shell
end

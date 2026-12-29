import CylTestScore

/-!
# Continuity and large-period limits of the certification data
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Real
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Cylinder
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Torus.ShortTrace Torus.ObservationGrid Five.Exterior
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
  {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
  {P : Plan m} {D : Plan n} {L : Period} {G : Mesh 1 → Mesh 1}
  {X Y T U V μ C u v : ℝ} {A B : Beam} {Z₀ : Period → ℝ} {W : ℕ → ℝ} {f : ℝ → ℝ}
open Five.Exterior.LimitRank (Z)
variable {z : ℝ}
open LimitRank (Fast pref Uniform)
variable {sp : Spectrum (Stress.rect Z₀)} {κ η δ ε γ M ρ σ : ℝ} {i : ℕ}
variable {ι : Type*} {J : Filter ι} {B₀ : ι → Base} {times : ι → ℝ} {N₀ : ι → ℕ}
open scoped NNReal InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {ψ : StateWord → E} {F : CommonTime.Flow E}
open CommonTime (Gap excited)
variable {S : Base} {R θ τ α : ℝ}
open Stress (effective heatMass)

lemma score_tends {R₀ B D : ι → ℝ} {U V : ι → ℂ} {u v : ℂ}
    (d : ℕ) (θ : ℝ) (j : Tendsto R₀ J (𝓝 R))
    (a : Tendsto U J (𝓝 u)) (b : Tendsto V J (𝓝 v)) (k : Tendsto B J (𝓝 H))
    (g : Tendsto D J (𝓝 K)) :
    Tendsto (fun i => score d θ (R₀ i) (U i) (V i) (B i) (D i)) J (𝓝 (score d θ R u v H K)) :=
  (j.const_sub _).min ((a.dist b).sub ((k.abs.mul_const (θ/d)).sqrt.add
    (g.abs.mul_const (θ/d)).sqrt))

lemma positive_score {u v : ℂ} (p : 0 < d) (w : u ≠ v) (H K : ℝ) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ 0 < score d θ d u v H K := by
  have t : Tendsto (fun z : ℝ => z) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h := (((t.div_const (d:ℝ)).const_mul |H|).sqrt).add
    (((t.div_const (d:ℝ)).const_mul |K|).sqrt)
  simp only [zero_div,mul_zero,Real.sqrt_zero,add_zero] at h
  obtain ⟨θ,q,e,b⟩ := ((eventually_mem_nhdsWithin (s:=Set.Ioi (0:ℝ)) (a:=(0:ℝ))).and
    ((t.eventually (gt_mem_nhds one_pos)).and (h.eventually (gt_mem_nhds (dist_pos.mpr w))))).exists
  exact ⟨θ,q,e,lt_min (sub_pos.mpr (threshold_gt p q e)) (sub_pos.mpr b)⟩

lemma reading_tends (l : ℕ) (h : Forward S.x S.y P) :
    Tendsto (reading S l P) atTop (𝓝 (limit l S.x S.y P)) :=
  (tends l S.px S.py h.1).comp grow_two

def noiseLimit (S : Base) (l : ℕ) (P : Plan m) :=
  (gram S l P P).re - ‖limit l S.x S.y P‖^2

lemma noise_tends (l : ℕ) (h : Forward S.x S.y P) :
    Tendsto (noise S l P) atTop (𝓝 (noiseLimit S l P)) :=
  ((Complex.continuous_re.tendsto _).comp
    (((tends l S.px S.py (h.pair h)).comp grow_two).const_mul (sign P))).sub
      ((reading_tends (S:=S) l h).norm.pow 2)

lemma rankAt_tends (h : HeatList (fun t => Stress.rect Z₀ t S.x S.y) W) (m : Stress.Edge W d) :
    Tendsto (rankAt Z₀ S) atTop (𝓝 (d:ℝ)) :=
  (m.effective_limit h).comp grow_two

#print axioms score_tends
#print axioms positive_score
#print axioms reading_tends
#print axioms noise_tends
#print axioms rankAt_tends

end YMCS.Marked.InfiniteBox.Cylinder

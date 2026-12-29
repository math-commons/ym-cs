import CloverShellTile
/-! Disjoint canonical tiles eventually embed on every separated moving sample, including across period seams. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

variable {f h : Field N → ℂ} {L : Period} {t u v : ℝ}
open scoped Classical
variable {S T : Set (Site N)} {D : Field N → ℂ}
variable {B : Fin n → Set (Site N)} {F : Fin n → Field N → ℂ}
variable {δ ρ σ : ℝ} {x y z : Site N} {X : Samples n}
variable {J A : Set (Site N)} {C E : ℝ}
variable {ε : ℝ} {c : Fin n → Site N}
variable {l : Fin n} {b : Fin n → Site M} {w v' : Axis → ℤ}

lemma near_tile (x : Site N) (s : Tile) :
    Near (3*width N) x (offset x (centerOffset s)) := by
  intro i
  let y := offset x (centerOffset s)
  have h : ((((x i).val:ℤ) + centerOffset s i : ℤ) : ZMod (N i).val) =
      (((y i).val:ℤ) : ZMod (N i).val) := by simp [y,offset]
  obtain ⟨m,e⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h
  have z : ((y i).val:ℝ) - ((x i).val + (centerOffset s i:ℝ)) = (N i).val * (m:ℝ) := by
    exact_mod_cast e
  have p : 0 < ((N i).val:ℝ) := by exact_mod_cast (N i).property
  have u : |(centerOffset s i:ℝ)| ≤ 3 := by
    exact_mod_cast (show |centerOffset s i| ≤ 3 by rw [abs_le]; unfold centerOffset; omega)
  refine ⟨m,?_⟩
  have r : posn y i - posn x i - m = (centerOffset s i:ℝ)/(N i).val := by
    unfold posn
    field_simp
    linarith
  rw [show posn (offset x (centerOffset s)) i = posn y i from rfl,r,
    abs_div,abs_of_pos p]
  exact (div_le_div_of_nonneg_right u p.le).trans
    (by simpa only [mul_one_div] using (mul_le_mul_of_nonneg_left (fine_width N i)
      (by norm_num : (0:ℝ) ≤ 3)))

lemma wide_eventually (h : L ∈ sizes) :
    ∀ᶠ r : Mesh 1 in approach thermalNode L, Wide r.sides := by
  have v : Tendsto thermalNode (approach (thermalNode (R:=1)) L) (𝓝 (0,L)) := tendsto_comap
  exact eventually_tall (r:=id) v.fst_nhds h v.snd_nhds 7

theorem tiles_fit (h : X ∈ separated n) :
    ∀ᶠ o : Observation 1 n in approach fieldNode X, Fits o.node := by
  obtain ⟨δ,p,s⟩ := positive_spacing h
  filter_upwards [(grid_tends X).eventually (wide_eventually h.1),
    (grid_tends X).eventually (fine_eventually h.1 p),spaced_far s p] with o w q u
  rintro ⟨i,y⟩ ⟨j,z⟩ e
  have v : i = j := by
    by_contra t
    have a := near_tile (o.node i) y
    change offset (o.node i) (centerOffset y) = offset (o.node j) (centerOffset z) at e
    rw [e] at a
    exact u i j t (enlarge (concatenate a (reverse (near_tile (o.node j) z)))
      (by linarith [width_le q]))
  subst j
  exact Prod.ext rfl (offset_inj w (o.node i) e)

end YMCS.Marked.Shell
end

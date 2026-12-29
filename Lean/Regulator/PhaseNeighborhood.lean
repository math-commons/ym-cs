import PhaseGerm
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexOrder ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice Comparison
noncomputable section
variable {M N : Shape} {l : ℕ+} {Y : Laws M} {W : Laws N}
    {s h β τ t r A B F c S : ℝ} {U V : Field M} {k : ℤ}
open Cells
variable {J : Laws (fine l M)} {D : Window l M}

variable {K H T C L δ q d : ℝ} {w : ℕ → ℝ} {R : ℕ}
    {P : Field (fine l M) → ℝ} {Q : Field M → ℝ}

open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.SeriesGradient
variable {ι : Type}

theorem Germ.control {Z : ι → Laws M} (u : Germ Z V) (n : ∀ i, (Z i).a V ≠ 0)
    {ζ : ι → ℂ} (e : ∀ i, ‖ζ i‖ = 1) :
    ∀ᶠ U in 𝓝 V, ∀ i, ‖direction (ζ i) (Z i) U - direction (ζ i) (Z i) V‖ ≤ 1/4 := by
  letI := u.finite
  have k : ∀ᶠ U in 𝓝 V, ‖u.u U‖ < 1/2 := by
    filter_upwards [u.small] with U q
    exact (pi_norm_lt_iff (by norm_num : (0:ℝ) < 1/2)).mpr fun j => by
      rw [Real.norm_eq_abs]; exact q j
  have p : Tendsto (fun U => u.C * ‖u.u U - u.u V‖) (𝓝 V) (𝓝 0) := by
    simpa using (u.cont.tendsto.sub (tendsto_const_nhds (x := u.u V))).norm.const_mul u.C
  filter_upwards [u.ratio,k,p.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4))] with U a b d
  intro i
  obtain ⟨c,f,l⟩ := a i
  exact (direction_move (e i) (n i) f l).trans ((lipschitz_read (u.log i) b
    k.self_of_nhds).trans ((mul_le_mul_of_nonneg_right (u.bound i) (norm_nonneg _)).trans d.le))

theorem common_sector {Z : ι → Laws M}
    (h : ∀ i, ∀ V, energy V = 0 → (Z i).a V ≠ 0 ∧
      ‖ph ((Z i).a V) - ph ((Z i).a 1)‖ ≤ 1/4)
    (c : ∀ V, energy V = 0 → Germ Z V) :
    ∃ S : ℝ, 0 < S ∧ ∀ i, Sector (align (Z i)) (Z i) S := by
  have n i := (h i 1 (by simp [energy,face])).1
  have a i : ‖align (Z i)‖ = 1 := by rw [align,RCLike.norm_conj,norm_ph (n i)]
  refine fixed_threshold _ _ a ?_ (fun V b => (c V b).control (fun i => (h i V b).1) a)
  intro V b i
  have j := (aligned (n i) V).trans_le (h i V b).2
  have t := Complex.re_le_norm (1 - direction (align (Z i)) (Z i) V)
  rw [Complex.sub_re,Complex.one_re,norm_sub_rev] at t
  linarith

theorem Tower.close (u : Tower N β k K H d Y Q B)
    (v : 0 ≤ K) (h : 0 ≤ H) (a : 0 < B) (s : 2*H ≤ B) :
    ∀ V, energy V = 0 → Y.a V ≠ 0 ∧ ‖ph (Y.a V)-ph (Y.a 1)‖ ≤ 1/4 := by
  intro V z
  obtain ⟨e,f⟩ := (u.real v h).2 V z
  exact ⟨e,f.trans ((div_le_iff₀ a).mpr (by linarith only [s]))⟩

end
end YMCS.Torus.Vacuum.Forest

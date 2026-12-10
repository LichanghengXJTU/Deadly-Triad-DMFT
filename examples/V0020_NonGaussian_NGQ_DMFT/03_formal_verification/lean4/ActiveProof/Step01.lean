import DMFTFoundations

noncomputable section

namespace V0020Cert

open DMFTFoundations

/-- Step 1 (V0020): Markov marginal mass conservation together with the
zero-source normalization of the emphatic trace path FGF
`Z[J_w, J_π, J_μ]`.

For a finite Markov kernel `P` whose `N` rows over the `B` target states are
stochastic (`∑_s P i s = 1`) and a normalized initial marginal `p`
(`∑_i p i = 1`), one Markov step preserves the total mass
(`∑_i ∑_s p i * P i s = ∑_i p i`), the new marginal is normalized
(`∑_i ∑_s p i * P i s = 1`), and the path FGF evaluated at zero sources
equals one. -/
theorem v0020_ngq_step01_markov_trace_fgf
    {Omega : Type*} (E : NormExpectation Omega) (L N M B : ℕ)
    (X_traj : Omega → ℕ → Param3) (P : Mat) (p : Vec)
    (h_row : ∀ i, i < N → sumN B (fun s => P i s) = 1)
    (h_marg : sumN N p = 1) :
    (sumN N (fun i => sumN B (fun s => p i * P i s)) = sumN N p) ∧
    (sumN N (fun i => sumN B (fun s => p i * P i s)) = 1) ∧
    (FGF_Z E L N M X_traj zero_sources = ⟨1, 0⟩) := by
  have h_step1 :
      sumN N (fun i => sumN B (fun s => p i * P i s))
        = sumN N (fun i => p i * sumN B (fun s => P i s)) := by
    apply sumN_ext
    intro i _
    exact sumN_scale_l B (p i) (fun s => P i s)
  have h_step2 :
      sumN N (fun i => p i * sumN B (fun s => P i s))
        = sumN N (fun i => p i * 1) := by
    apply sumN_ext
    intro i hi
    exact congrArg (fun x => p i * x) (h_row i hi)
  have h_step3 :
      sumN N (fun i => p i * 1) = sumN N p := by
    apply sumN_ext
    intro i _
    exact mul_one (p i)
  have h_cons :
      sumN N (fun i => sumN B (fun s => p i * P i s)) = sumN N p :=
    h_step1.trans (h_step2.trans h_step3)
  have h_norm :
      sumN N (fun i => sumN B (fun s => p i * P i s)) = 1 :=
    h_cons.trans h_marg
  exact And.intro h_cons (And.intro h_norm
    (eq05_fgf_zero_source_normalization E L N M X_traj))

end V0020Cert

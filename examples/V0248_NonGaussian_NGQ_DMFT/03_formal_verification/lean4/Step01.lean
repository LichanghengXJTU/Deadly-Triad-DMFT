import DMFTFoundations

noncomputable section

namespace V0248Cert

open DMFTFoundations

def Step01_sourceFactor (L N M : ℕ) (jw jpi jmu : Vec) (x : Param3) : ℝ :=
  Real.exp (dot L jw x.p_w + dot N jpi x.p_pi + dot M jmu x.p_mu)

theorem Step01_prior
    {Omega : Type*} (E : NormExpectation Omega)
    (L N M S_cnt : ℕ)
    (X_traj : Omega → ℕ → Param3)
    (p_cur : ℕ → ℝ) (P_mu : ℕ → ℕ → ℝ)
    (sig_pi sig_mu tau R : ℝ)
    (hE_norm : E.E_val (fun _ => (1 : ℝ)) = 1)
    (hp_cur : sumN S_cnt p_cur = 1)
    (hP_row : ∀ s, s < S_cnt → sumN S_cnt (fun sp => P_mu s sp) = 1) :
    (∀ n : ℕ,
      E.E_val (fun ω =>
        Step01_sourceFactor L N M
          (fun _ : ℕ => (0 : ℝ))
          (fun _ : ℕ => (0 : ℝ))
          (fun _ : ℕ => (0 : ℝ))
          (X_traj ω n)) = 1) ∧
    (FGF_Z E L N M X_traj zero_sources = ⟨(1 : ℝ), (0 : ℝ)⟩) ∧
    (sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1) ∧
    (((sig_mu / sig_pi) *
      Real.exp ((-(R ^ 2)) / (2 * sig_pi ^ 2) +
                ((R - tau) ^ 2) / (2 * sig_mu ^ 2))) =
     ((sig_mu / sig_pi) *
      (Real.exp ((-(R ^ 2)) / (2 * sig_pi ^ 2)) *
       Real.exp (((R - tau) ^ 2) / (2 * sig_mu ^ 2))))) := by
  have hsrc :
      ∀ n : ℕ,
        E.E_val (fun ω =>
          Step01_sourceFactor L N M
            (fun _ : ℕ => (0 : ℝ))
            (fun _ : ℕ => (0 : ℝ))
            (fun _ : ℕ => (0 : ℝ))
            (X_traj ω n)) = 1 := by
    intro n
    have hpoint : ∀ ω : Omega,
        Step01_sourceFactor L N M
          (fun _ : ℕ => (0 : ℝ))
          (fun _ : ℕ => (0 : ℝ))
          (fun _ : ℕ => (0 : ℝ))
          (X_traj ω n) = 1 := by
      intro ω
      unfold Step01_sourceFactor
      have hdw : dot L (fun _ : ℕ => (0 : ℝ)) (X_traj ω n).p_w = 0 :=
        dot_zero_l L (X_traj ω n).p_w
      have hdpi : dot N (fun _ : ℕ => (0 : ℝ)) (X_traj ω n).p_pi = 0 :=
        dot_zero_l N (X_traj ω n).p_pi
      have hdmu : dot M (fun _ : ℕ => (0 : ℝ)) (X_traj ω n).p_mu = 0 :=
        dot_zero_l M (X_traj ω n).p_mu
      rw [hdw, hdpi, hdmu]
      have hz : (0 : ℝ) + 0 + 0 = 0 := by ring
      rw [hz]
      exact Real.exp_zero
    have heq :
        E.E_val (fun ω =>
          Step01_sourceFactor L N M
            (fun _ : ℕ => (0 : ℝ))
            (fun _ : ℕ => (0 : ℝ))
            (fun _ : ℕ => (0 : ℝ))
            (X_traj ω n)) =
        E.E_val (fun _ : Omega => (1 : ℝ)) := by
      apply E.E_ext
      intro ω
      exact hpoint ω
    exact heq.trans hE_norm

  have hfgf : FGF_Z E L N M X_traj zero_sources = ⟨(1 : ℝ), (0 : ℝ)⟩ := by
    exact eq05_fgf_zero_source_normalization E L N M X_traj

  have hmass :
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 := by
    calc
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp))
          = sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) := by
              exact sumN_comm S_cnt S_cnt (fun sp s => p_cur s * P_mu s sp)
      _ = sumN S_cnt (fun s => p_cur s * sumN S_cnt (fun sp => P_mu s sp)) := by
              apply sumN_ext
              intro s hs
              exact sumN_scale_l S_cnt (p_cur s) (fun sp => P_mu s sp)
      _ = sumN S_cnt (fun s => p_cur s) := by
              apply sumN_ext
              intro s hs
              rw [hP_row s hs]
              ring
      _ = 1 := hp_cur

  have hrho :
      ((sig_mu / sig_pi) *
        Real.exp ((-(R ^ 2)) / (2 * sig_pi ^ 2) +
                  ((R - tau) ^ 2) / (2 * sig_mu ^ 2))) =
      ((sig_mu / sig_pi) *
        (Real.exp ((-(R ^ 2)) / (2 * sig_pi ^ 2)) *
         Real.exp (((R - tau) ^ 2) / (2 * sig_mu ^ 2)))) := by
    rw [Real.exp_add]

  exact ⟨hsrc, ⟨hfgf, ⟨hmass, hrho⟩⟩⟩

-- The original path and exponent identities and the actual Gaussian density quotient.
theorem v0248_ngq_step01_markov_trace_fgf :
  (∀ {Omega : Type} (E : NormExpectation Omega)
    (L N M S_cnt : ℕ)
    (X_traj : Omega → ℕ → Param3)
    (p_cur : ℕ → ℝ) (P_mu : ℕ → ℕ → ℝ)
    (sig_pi sig_mu tau R : ℝ)
    (hE_norm : E.E_val (fun _ => (1 : ℝ)) = 1)
    (hp_cur : sumN S_cnt p_cur = 1)
    (hP_row : ∀ s, s < S_cnt → sumN S_cnt (fun sp => P_mu s sp) = 1),
      (∀ n : ℕ,
      E.E_val (fun ω =>
        Step01_sourceFactor L N M
          (fun _ : ℕ => (0 : ℝ))
          (fun _ : ℕ => (0 : ℝ))
          (fun _ : ℕ => (0 : ℝ))
          (X_traj ω n)) = 1) ∧
    (FGF_Z E L N M X_traj zero_sources = ⟨(1 : ℝ), (0 : ℝ)⟩) ∧
    (sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1) ∧
    (((sig_mu / sig_pi) *
      Real.exp ((-(R ^ 2)) / (2 * sig_pi ^ 2) +
                ((R - tau) ^ 2) / (2 * sig_mu ^ 2))) =
     ((sig_mu / sig_pi) *
      (Real.exp ((-(R ^ 2)) / (2 * sig_pi ^ 2)) *
       Real.exp (((R - tau) ^ 2) / (2 * sig_mu ^ 2)))))) ∧
  (∀ (mPi mMu sPi sMu xi : ℝ), 0 < sPi → 0 < sMu →
   rho_from_densities mPi mMu sPi sMu (mMu + sMu * xi) =
   rho_compact_R sPi sMu (mMu - mPi) xi ∧
   rho_compact_R sPi sMu (mMu - mPi) xi =
   rho_expanded_tau_xi sPi sMu (mMu - mPi) xi) := by
  constructor
  · exact @Step01_prior
  · intro mPi mMu sPi sMu xi hPi hMu
    exact eq02_v0001_gaussian_importance_ratio mPi mMu sPi sMu xi hPi hMu

end V0248Cert

end

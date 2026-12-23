import DMFTFoundations

noncomputable section

namespace V0193Cert

open DMFTFoundations

theorem v0193_ngq_step05_trace_Q_parameters
    (B : ℕ) (P : Param4) (Kss kc ka : ℝ)
    (h_lock_w_eta : ∀ b, b < B → P.p4_w b = P.p4_aux b)
    (h_lock_pi_mu : ∀ b, b < B → P.p4_pi b = P.p4_mu b)
    (h_kc : kc ^ 2 = (1 / (B : ℝ)) * sumN B (fun b => P.p4_w b * P.p4_w b))
    (h_ka : ka ^ 2 = (1 / (B : ℝ)) * sumN B (fun b => P.p4_pi b * P.p4_pi b))
    (h_kca : kc * ka = (1 / (B : ℝ)) * sumN B (fun b => P.p4_w b * P.p4_pi b)) :
    ((1 / (B : ℝ)) * sumN B (fun b => P.p4_w b * P.p4_w b) = kc ^ 2) ∧
    ((1 / (B : ℝ)) * sumN B (fun b => P.p4_pi b * P.p4_pi b) = ka ^ 2) ∧
    ((1 / (B : ℝ)) * sumN B (fun b => P.p4_w b * P.p4_pi b) = kc * ka) ∧
    ((1 / (B : ℝ)) * sumN B (fun b => P.p4_aux b * P.p4_aux b) = kc ^ 2) ∧
    ((1 / (B : ℝ)) * sumN B (fun b => P.p4_w b * P.p4_aux b) = kc ^ 2) ∧
    ((1 / (B : ℝ)) * sumN B (fun b => P.p4_pi b * P.p4_aux b) = kc * ka) ∧
    ((1 / (B : ℝ)) * sumN B (fun b => P.p4_mu b * P.p4_mu b) = ka ^ 2) ∧
    ((1 / (B : ℝ)) * sumN B (fun b => P.p4_pi b * P.p4_mu b) = ka ^ 2) ∧
    ((1 / (B : ℝ)) * sumN B (fun b =>
        (P.p4_w b * P.p4_w b) * Kss
      + (P.p4_w b * P.p4_pi b) * Kss
      + (P.p4_pi b * P.p4_w b) * Kss
      + (P.p4_pi b * P.p4_pi b) * Kss
      + (P.p4_aux b * P.p4_aux b)
      + (P.p4_w b * P.p4_aux b)
      + (P.p4_pi b * P.p4_aux b)) =
      kc ^ 2 * Kss + (kc * ka) * Kss + (kc * ka) * Kss + ka ^ 2 * Kss
      + kc ^ 2 + kc ^ 2 + (kc * ka)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact h_kc.symm
  · exact h_ka.symm
  · exact h_kca.symm
  · have hsum : sumN B (fun b => P.p4_aux b * P.p4_aux b) =
        sumN B (fun b => P.p4_w b * P.p4_w b) := by
      apply sumN_ext
      intro b hb
      rw [← h_lock_w_eta b hb]
    rw [hsum]
    exact h_kc.symm
  · have hsum : sumN B (fun b => P.p4_w b * P.p4_aux b) =
        sumN B (fun b => P.p4_w b * P.p4_w b) := by
      apply sumN_ext
      intro b hb
      rw [← h_lock_w_eta b hb]
    rw [hsum]
    exact h_kc.symm
  · have hsum : sumN B (fun b => P.p4_pi b * P.p4_aux b) =
        sumN B (fun b => P.p4_w b * P.p4_pi b) := by
      apply sumN_ext
      intro b hb
      rw [← h_lock_w_eta b hb]
      rw [mul_comm]
    rw [hsum]
    exact h_kca.symm
  · have hsum : sumN B (fun b => P.p4_mu b * P.p4_mu b) =
        sumN B (fun b => P.p4_pi b * P.p4_pi b) := by
      apply sumN_ext
      intro b hb
      rw [← h_lock_pi_mu b hb]
    rw [hsum]
    exact h_ka.symm
  · have hsum : sumN B (fun b => P.p4_pi b * P.p4_mu b) =
        sumN B (fun b => P.p4_pi b * P.p4_pi b) := by
      apply sumN_ext
      intro b hb
      rw [← h_lock_pi_mu b hb]
    rw [hsum]
    exact h_ka.symm
  · have hquad_rewrite :
        sumN B (fun b =>
            (P.p4_w b * P.p4_w b) * Kss
          + (P.p4_w b * P.p4_pi b) * Kss
          + (P.p4_pi b * P.p4_w b) * Kss
          + (P.p4_pi b * P.p4_pi b) * Kss
          + (P.p4_aux b * P.p4_aux b)
          + (P.p4_w b * P.p4_aux b)
          + (P.p4_pi b * P.p4_aux b)) =
        sumN B (fun b =>
            (P.p4_w b * P.p4_w b) * Kss
          + (P.p4_w b * P.p4_pi b) * Kss
          + (P.p4_w b * P.p4_pi b) * Kss
          + (P.p4_pi b * P.p4_pi b) * Kss
          + (P.p4_w b * P.p4_w b)
          + (P.p4_w b * P.p4_w b)
          + (P.p4_w b * P.p4_pi b)) := by
      apply sumN_ext
      intro b hb
      rw [← h_lock_w_eta b hb]
      ring
    have hlin7 : ∀ (f1 f2 f3 f4 f5 f6 f7 : ℕ → ℝ),
        sumN B (fun b => f1 b + f2 b + f3 b + f4 b + f5 b + f6 b + f7 b)
          = sumN B f1 + sumN B f2 + sumN B f3 + sumN B f4 + sumN B f5 + sumN B f6 + sumN B f7 := by
      intro f1 f2 f3 f4 f5 f6 f7
      simp only [sumN_plus]
    have hlin_rewritten :
        sumN B (fun b =>
            (P.p4_w b * P.p4_w b) * Kss
          + (P.p4_w b * P.p4_pi b) * Kss
          + (P.p4_w b * P.p4_pi b) * Kss
          + (P.p4_pi b * P.p4_pi b) * Kss
          + (P.p4_w b * P.p4_w b)
          + (P.p4_w b * P.p4_w b)
          + (P.p4_w b * P.p4_pi b)) =
        (sumN B (fun b => P.p4_w b * P.p4_w b)) * Kss
        + (sumN B (fun b => P.p4_w b * P.p4_pi b)) * Kss
        + (sumN B (fun b => P.p4_w b * P.p4_pi b)) * Kss
        + (sumN B (fun b => P.p4_pi b * P.p4_pi b)) * Kss
        + sumN B (fun b => P.p4_w b * P.p4_w b)
        + sumN B (fun b => P.p4_w b * P.p4_w b)
        + sumN B (fun b => P.p4_w b * P.p4_pi b) := by
      rw [hlin7
        (fun b => (P.p4_w b * P.p4_w b) * Kss)
        (fun b => (P.p4_w b * P.p4_pi b) * Kss)
        (fun b => (P.p4_w b * P.p4_pi b) * Kss)
        (fun b => (P.p4_pi b * P.p4_pi b) * Kss)
        (fun b => P.p4_w b * P.p4_w b)
        (fun b => P.p4_w b * P.p4_w b)
        (fun b => P.p4_w b * P.p4_pi b)]
      simp only [sumN_scale_r]
    have hdist :
        (1 / (B : ℝ)) *
          ((sumN B (fun b => P.p4_w b * P.p4_w b)) * Kss
           + (sumN B (fun b => P.p4_w b * P.p4_pi b)) * Kss
           + (sumN B (fun b => P.p4_w b * P.p4_pi b)) * Kss
           + (sumN B (fun b => P.p4_pi b * P.p4_pi b)) * Kss
           + sumN B (fun b => P.p4_w b * P.p4_w b)
           + sumN B (fun b => P.p4_w b * P.p4_w b)
           + sumN B (fun b => P.p4_w b * P.p4_pi b)) =
        ((1 / (B : ℝ)) * sumN B (fun b => P.p4_w b * P.p4_w b)) * Kss
        + ((1 / (B : ℝ)) * sumN B (fun b => P.p4_w b * P.p4_pi b)) * Kss
        + ((1 / (B : ℝ)) * sumN B (fun b => P.p4_w b * P.p4_pi b)) * Kss
        + ((1 / (B : ℝ)) * sumN B (fun b => P.p4_pi b * P.p4_pi b)) * Kss
        + (1 / (B : ℝ)) * sumN B (fun b => P.p4_w b * P.p4_w b)
        + (1 / (B : ℝ)) * sumN B (fun b => P.p4_w b * P.p4_w b)
        + (1 / (B : ℝ)) * sumN B (fun b => P.p4_w b * P.p4_pi b) := by
      ring
    rw [hquad_rewrite, hlin_rewritten, hdist]
    rw [← h_kc, ← h_ka, ← h_kca]

end V0193Cert

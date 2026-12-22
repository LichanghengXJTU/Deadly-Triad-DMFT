import DMFTFoundations

noncomputable section

namespace V0059Cert

open DMFTFoundations

theorem v0059_ngq_step05_trace_Q_parameters
    (B : ℕ) (eta_w eta_pi sig_pi2 : ℝ)
    (rho Delta R kc ka : ℕ → ℝ) (K : ℕ → ℕ → ℝ) :
    sumN B (fun b => sumN B (fun b' =>
      ((eta_w / (B : ℝ)) * rho b * Delta b * kc b) * K b b' *
        ((eta_w / (B : ℝ)) * rho b' * Delta b' * kc b')))
      = (eta_w / (B : ℝ)) ^ 2 *
        sumN B (fun b => sumN B (fun b' =>
          (rho b * Delta b * kc b) * K b b' *
            (rho b' * Delta b' * kc b'))) ∧
    sumN B (fun b => sumN B (fun b' =>
      ((eta_pi / ((B : ℝ) * sig_pi2)) * rho b * Delta b * R b * ka b) * K b b' *
        ((eta_pi / ((B : ℝ) * sig_pi2)) * rho b' * Delta b' * R b' * ka b')))
      = (eta_pi / ((B : ℝ) * sig_pi2)) ^ 2 *
        sumN B (fun b => sumN B (fun b' =>
          (rho b * Delta b * R b * ka b) * K b b' *
            (rho b' * Delta b' * R b' * ka b'))) ∧
    sumN B (fun b => sumN B (fun b' =>
      ((eta_w / (B : ℝ)) * rho b * Delta b * kc b) * K b b' *
        ((eta_pi / ((B : ℝ) * sig_pi2)) * rho b' * Delta b' * R b' * ka b')))
      = (eta_w / (B : ℝ)) * (eta_pi / ((B : ℝ) * sig_pi2)) *
        sumN B (fun b => sumN B (fun b' =>
          (rho b * Delta b * kc b) * K b b' *
            (rho b' * Delta b' * R b' * ka b'))) := by
  constructor
  · have hinner : ∀ i : ℕ,
        sumN B (fun j : ℕ =>
          ((eta_w / (B : ℝ)) * rho i * Delta i * kc i) * K i j *
            ((eta_w / (B : ℝ)) * rho j * Delta j * kc j)) =
        (eta_w / (B : ℝ)) ^ 2 *
          sumN B (fun j : ℕ =>
            (rho i * Delta i * kc i) * K i j *
              (rho j * Delta j * kc j)) := by
      intro i
      rw [← sumN_scale_l]
      apply sumN_ext
      intro j hj
      ring
    calc
      sumN B (fun i : ℕ => sumN B (fun j : ℕ =>
        ((eta_w / (B : ℝ)) * rho i * Delta i * kc i) * K i j *
          ((eta_w / (B : ℝ)) * rho j * Delta j * kc j))) =
          sumN B (fun i : ℕ => (eta_w / (B : ℝ)) ^ 2 *
            sumN B (fun j : ℕ =>
              (rho i * Delta i * kc i) * K i j *
                (rho j * Delta j * kc j))) := by
        apply sumN_ext
        intro i hi
        exact hinner i
      _ = (eta_w / (B : ℝ)) ^ 2 *
          sumN B (fun i : ℕ => sumN B (fun j : ℕ =>
            (rho i * Delta i * kc i) * K i j *
              (rho j * Delta j * kc j))) := by
        rw [sumN_scale_l]
  constructor
  · have hinner : ∀ i : ℕ,
        sumN B (fun j : ℕ =>
          ((eta_pi / ((B : ℝ) * sig_pi2)) * rho i * Delta i * R i * ka i) * K i j *
            ((eta_pi / ((B : ℝ) * sig_pi2)) * rho j * Delta j * R j * ka j)) =
        (eta_pi / ((B : ℝ) * sig_pi2)) ^ 2 *
          sumN B (fun j : ℕ =>
            (rho i * Delta i * R i * ka i) * K i j *
              (rho j * Delta j * R j * ka j)) := by
      intro i
      rw [← sumN_scale_l]
      apply sumN_ext
      intro j hj
      ring
    calc
      sumN B (fun i : ℕ => sumN B (fun j : ℕ =>
        ((eta_pi / ((B : ℝ) * sig_pi2)) * rho i * Delta i * R i * ka i) * K i j *
          ((eta_pi / ((B : ℝ) * sig_pi2)) * rho j * Delta j * R j * ka j))) =
          sumN B (fun i : ℕ => (eta_pi / ((B : ℝ) * sig_pi2)) ^ 2 *
            sumN B (fun j : ℕ =>
              (rho i * Delta i * R i * ka i) * K i j *
                (rho j * Delta j * R j * ka j))) := by
        apply sumN_ext
        intro i hi
        exact hinner i
      _ = (eta_pi / ((B : ℝ) * sig_pi2)) ^ 2 *
          sumN B (fun i : ℕ => sumN B (fun j : ℕ =>
            (rho i * Delta i * R i * ka i) * K i j *
              (rho j * Delta j * R j * ka j))) := by
        rw [sumN_scale_l]
  · have hinner : ∀ i : ℕ,
        sumN B (fun j : ℕ =>
          ((eta_w / (B : ℝ)) * rho i * Delta i * kc i) * K i j *
            ((eta_pi / ((B : ℝ) * sig_pi2)) * rho j * Delta j * R j * ka j)) =
        (eta_w / (B : ℝ)) * (eta_pi / ((B : ℝ) * sig_pi2)) *
          sumN B (fun j : ℕ =>
            (rho i * Delta i * kc i) * K i j *
              (rho j * Delta j * R j * ka j)) := by
      intro i
      rw [← sumN_scale_l]
      apply sumN_ext
      intro j hj
      ring
    calc
      sumN B (fun i : ℕ => sumN B (fun j : ℕ =>
        ((eta_w / (B : ℝ)) * rho i * Delta i * kc i) * K i j *
          ((eta_pi / ((B : ℝ) * sig_pi2)) * rho j * Delta j * R j * ka j))) =
          sumN B (fun i : ℕ =>
            (eta_w / (B : ℝ)) * (eta_pi / ((B : ℝ) * sig_pi2)) *
              sumN B (fun j : ℕ =>
                (rho i * Delta i * kc i) * K i j *
                  (rho j * Delta j * R j * ka j))) := by
        apply sumN_ext
        intro i hi
        exact hinner i
      _ = (eta_w / (B : ℝ)) * (eta_pi / ((B : ℝ) * sig_pi2)) *
          sumN B (fun i : ℕ => sumN B (fun j : ℕ =>
            (rho i * Delta i * kc i) * K i j *
              (rho j * Delta j * R j * ka j))) := by
        rw [sumN_scale_l]

end V0059Cert

end

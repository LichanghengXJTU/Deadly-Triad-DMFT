import DMFTFoundations

noncomputable section

namespace V0259Cert

open DMFTFoundations

theorem v0259_ngq_step07_kernel_span_projection
    (N S_cnt : ℕ) (inv_sN : ℝ) (Phi : Mat) (c_w w_vec : Vec) (s : ℕ)
    (h_w_def : ∀ j, j < N → w_vec j = inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) :
    inv_sN * sumN N (fun j => w_vec j * Phi s j) =
      sumN S_cnt (fun u => gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
  have hsum :
      sumN N (fun j => w_vec j * Phi s j) =
        sumN N (fun j => (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j) := by
    apply sumN_ext
    intro j hj
    rw [h_w_def j hj]
  have hstep1 :
      sumN N (fun j => (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j) =
        sumN N (fun j =>
          sumN S_cnt (fun u => (inv_sN * (Phi u j * c_w u)) * Phi s j)) := by
    apply sumN_ext
    intro j _
    rw [← sumN_scale_l S_cnt inv_sN (fun u => Phi u j * c_w u)]
    rw [← sumN_scale_r S_cnt (Phi s j)
      (fun u => inv_sN * (Phi u j * c_w u))]
  have hcomm :
      sumN N (fun j =>
          sumN S_cnt (fun u => (inv_sN * (Phi u j * c_w u)) * Phi s j)) =
        sumN S_cnt (fun u =>
          sumN N (fun j => (inv_sN * (Phi u j * c_w u)) * Phi s j)) := by
    exact sumN_comm N S_cnt
      (fun j u => (inv_sN * (Phi u j * c_w u)) * Phi s j)
  have hterm : ∀ u : ℕ,
      inv_sN * sumN N (fun j => (inv_sN * (Phi u j * c_w u)) * Phi s j) =
        gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u := by
    intro u
    unfold gram_from_Phi
    have hinner :
        sumN N (fun j => (inv_sN * (Phi u j * c_w u)) * Phi s j) =
          (inv_sN * c_w u) * sumN N (fun j => Phi u j * Phi s j) := by
      have hfun :
          (fun j : ℕ => (inv_sN * (Phi u j * c_w u)) * Phi s j) =
            (fun j : ℕ => (inv_sN * c_w u) * (Phi u j * Phi s j)) := by
        funext j
        ring
      rw [hfun]
      exact sumN_scale_l N (inv_sN * c_w u) (fun j => Phi u j * Phi s j)
    have hswap :
        sumN N (fun j => Phi u j * Phi s j) =
          sumN N (fun j => Phi s j * Phi u j) := by
      apply sumN_ext
      intro j _
      ring
    rw [hinner, hswap]
    ring
  calc
    inv_sN * sumN N (fun j => w_vec j * Phi s j)
        = inv_sN * sumN N
            (fun j => (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j) := by
          rw [hsum]
    _ = inv_sN * sumN N (fun j =>
          sumN S_cnt (fun u => (inv_sN * (Phi u j * c_w u)) * Phi s j)) := by
        rw [hstep1]
    _ = inv_sN * sumN S_cnt (fun u =>
          sumN N (fun j => (inv_sN * (Phi u j * c_w u)) * Phi s j)) := by
        rw [hcomm]
    _ = sumN S_cnt (fun u =>
          inv_sN * sumN N (fun j => (inv_sN * (Phi u j * c_w u)) * Phi s j)) := by
        rw [← sumN_scale_l S_cnt inv_sN
          (fun u => sumN N (fun j => (inv_sN * (Phi u j * c_w u)) * Phi s j))]
    _ = sumN S_cnt (fun u => gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
        apply sumN_ext
        intro u _
        exact hterm u

end V0259Cert

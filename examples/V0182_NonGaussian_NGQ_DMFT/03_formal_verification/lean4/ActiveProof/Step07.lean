import DMFTFoundations

noncomputable section

namespace V0182Cert

open DMFTFoundations

theorem v0182_ngq_step07_kernel_span_projection
    (N S_cnt : ℕ) (inv_sN : ℝ) (Phi : Mat) (s : ℕ)
    (c_w w_vec : Vec)
    (hw : ∀ j, j < N → w_vec j = inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) :
    inv_sN * sumN N (fun j => w_vec j * Phi s j) =
      sumN S_cnt (fun u => gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
  have hsum_w :
      sumN N (fun j => w_vec j * Phi s j) =
        sumN N (fun j => inv_sN * (sumN S_cnt (fun u => Phi u j * c_w u) * Phi s j)) := by
    apply sumN_ext N
    intro j hj
    rw [hw j hj]
    ring
  have hscaled :
      inv_sN * sumN N (fun j => inv_sN * (sumN S_cnt (fun u => Phi u j * c_w u) * Phi s j)) =
        (inv_sN * inv_sN) *
          sumN N (fun j => sumN S_cnt (fun u => Phi u j * c_w u) * Phi s j) := by
    rw [sumN_scale_l N inv_sN
      (fun j => sumN S_cnt (fun u => Phi u j * c_w u) * Phi s j)]
    ring
  have hdouble :
      sumN N (fun j => sumN S_cnt (fun u => Phi u j * c_w u) * Phi s j) =
        sumN S_cnt (fun u => sumN N (fun j => (Phi u j * c_w u) * Phi s j)) := by
    have hinner :
        sumN N (fun j => sumN S_cnt (fun u => Phi u j * c_w u) * Phi s j) =
          sumN N (fun j => sumN S_cnt (fun u => (Phi u j * c_w u) * Phi s j)) := by
      apply sumN_ext N
      intro j hj
      exact (sumN_scale_r S_cnt (Phi s j) (fun u => Phi u j * c_w u)).symm
    rw [hinner]
    exact sumN_comm N S_cnt (fun j u => (Phi u j * c_w u) * Phi s j)
  have hcollapse :
      (inv_sN * inv_sN) *
          sumN S_cnt (fun u => sumN N (fun j => (Phi u j * c_w u) * Phi s j)) =
        sumN S_cnt (fun u => gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
    rw [← sumN_scale_l S_cnt (inv_sN * inv_sN)
      (fun u => sumN N (fun j => (Phi u j * c_w u) * Phi s j))]
    apply sumN_ext S_cnt
    intro u hu
    unfold gram_from_Phi
    have hfactor :
        sumN N (fun j => (Phi u j * c_w u) * Phi s j) =
          (sumN N (fun j => Phi s j * Phi u j)) * c_w u := by
      have hcommterm :
          sumN N (fun j => (Phi u j * c_w u) * Phi s j) =
            sumN N (fun j => (Phi s j * Phi u j) * c_w u) := by
        apply sumN_ext N
        intro j hj
        ring
      rw [hcommterm]
      exact sumN_scale_r N (c_w u) (fun j => Phi s j * Phi u j)
    rw [hfactor]
    ring
  calc
    inv_sN * sumN N (fun j => w_vec j * Phi s j)
        = inv_sN * sumN N (fun j => inv_sN * (sumN S_cnt (fun u => Phi u j * c_w u) * Phi s j)) := by
          rw [hsum_w]
    _ = (inv_sN * inv_sN) *
          sumN N (fun j => sumN S_cnt (fun u => Phi u j * c_w u) * Phi s j) := hscaled
    _ = (inv_sN * inv_sN) *
          sumN S_cnt (fun u => sumN N (fun j => (Phi u j * c_w u) * Phi s j)) := by
          rw [hdouble]
    _ = sumN S_cnt (fun u => gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := hcollapse

end V0182Cert

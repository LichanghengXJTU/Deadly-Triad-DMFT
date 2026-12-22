import DMFTFoundations

noncomputable section

namespace V0061Cert

open DMFTFoundations

theorem v0061_ngq_step07_kernel_span_projection
    (N S_cnt : ℕ) (inv_sN : ℝ) (Phi : Mat) (c_w w_vec : Vec) (s : ℕ)
    (hw : ∀ j, j < N → w_vec j = inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) :
    inv_sN * sumN N (fun j => w_vec j * Phi s j)
      = sumN S_cnt (fun u => gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
  have hsub : sumN N (fun j => w_vec j * Phi s j)
      = sumN N (fun j => (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j) := by
    apply sumN_ext
    intro j hj
    rw [hw j hj]
  have hnested : sumN N (fun j => (sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j)
      = sumN S_cnt (fun u => sumN N (fun j => (Phi u j * c_w u) * Phi s j)) := by
    calc
      sumN N (fun j => (sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j)
          = sumN N (fun j => sumN S_cnt (fun u => (Phi u j * c_w u) * Phi s j)) := by
            apply sumN_ext
            intro j hj
            rw [← sumN_scale_r S_cnt (Phi s j) (fun u => Phi u j * c_w u)]
      _ = sumN S_cnt (fun u => sumN N (fun j => (Phi u j * c_w u) * Phi s j)) := by
            rw [sumN_comm N S_cnt (fun j u => (Phi u j * c_w u) * Phi s j)]
  have hpoint : ∀ u, gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u
      = (inv_sN * inv_sN) * sumN N (fun j => (Phi u j * c_w u) * Phi s j) := by
    intro u
    unfold gram_from_Phi
    rw [show ((inv_sN * inv_sN) * sumN N (fun j => Phi s j * Phi u j)) * c_w u
          = (inv_sN * inv_sN) * (sumN N (fun j => Phi s j * Phi u j) * c_w u) by ring]
    congr 1
    rw [← sumN_scale_r N (c_w u) (fun j => Phi s j * Phi u j)]
    apply sumN_ext
    intro j hj
    ring
  have hR : sumN S_cnt (fun u => gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u)
      = (inv_sN * inv_sN) * sumN S_cnt (fun u => sumN N (fun j => (Phi u j * c_w u) * Phi s j)) := by
    calc
      sumN S_cnt (fun u => gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u)
          = sumN S_cnt (fun u => (inv_sN * inv_sN) * sumN N (fun j => (Phi u j * c_w u) * Phi s j)) := by
            apply sumN_ext
            intro u hu
            exact hpoint u
      _ = (inv_sN * inv_sN) * sumN S_cnt (fun u => sumN N (fun j => (Phi u j * c_w u) * Phi s j)) := by
            rw [sumN_scale_l S_cnt (inv_sN * inv_sN)
              (fun u => sumN N (fun j => (Phi u j * c_w u) * Phi s j))]
  calc
    inv_sN * sumN N (fun j => w_vec j * Phi s j)
        = inv_sN * sumN N (fun j => (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j) := by
            rw [hsub]
    _ = inv_sN * sumN N (fun j => inv_sN * ((sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j)) := by
            congr 1
            apply sumN_ext
            intro j hj
            ring
    _ = inv_sN * (inv_sN * sumN N (fun j => (sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j)) := by
            rw [sumN_scale_l N inv_sN
              (fun j => (sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j)]
    _ = (inv_sN * inv_sN) * sumN N (fun j => (sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j) := by
            ring
    _ = (inv_sN * inv_sN) * sumN S_cnt (fun u => sumN N (fun j => (Phi u j * c_w u) * Phi s j)) := by
            rw [hnested]
    _ = sumN S_cnt (fun u => gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
            exact hR.symm

end V0061Cert

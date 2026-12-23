import DMFTFoundations

noncomputable section

namespace V0190Cert

open DMFTFoundations

theorem v0190_ngq_step07_kernel_span_projection
    (N S_cnt : ℕ) (inv_sN : ℝ) (Phi : Mat) (c_w w_vec : Vec) (s : ℕ)
    (hw : ∀ j, j < N → w_vec j = inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) :
    inv_sN * sumN N (fun j => w_vec j * Phi s j) =
      sumN S_cnt (fun u => gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
  have hL1 :
      sumN N (fun j => w_vec j * Phi s j) =
        inv_sN * sumN N
          (fun j => sumN S_cnt (fun u => Phi u j * c_w u) * Phi s j) := by
    calc
      sumN N (fun j => w_vec j * Phi s j)
          = sumN N
              (fun j => (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j) := by
            apply sumN_ext
            intro j hj
            rw [hw j hj]
      _ = sumN N
              (fun j => inv_sN *
                (sumN S_cnt (fun u => Phi u j * c_w u) * Phi s j)) := by
            apply sumN_ext
            intro j hj
            ring
      _ = inv_sN * sumN N
              (fun j => sumN S_cnt (fun u => Phi u j * c_w u) * Phi s j) := by
            exact sumN_scale_l N inv_sN
              (fun j => sumN S_cnt (fun u => Phi u j * c_w u) * Phi s j)
  have hA :
      sumN N (fun j => sumN S_cnt (fun u => Phi u j * c_w u) * Phi s j) =
        sumN N (fun j => sumN S_cnt (fun u => (Phi u j * c_w u) * Phi s j)) := by
    apply sumN_ext
    intro j hj
    exact (sumN_scale_r S_cnt (Phi s j)
      (fun u => Phi u j * c_w u)).symm
  have hB :
      sumN N (fun j => sumN S_cnt (fun u => (Phi u j * c_w u) * Phi s j)) =
        sumN S_cnt (fun u => sumN N (fun j => (Phi u j * c_w u) * Phi s j)) := by
    exact sumN_comm N S_cnt (fun j u => (Phi u j * c_w u) * Phi s j)
  have hC : ∀ u,
      sumN N (fun j => (Phi u j * c_w u) * Phi s j) =
        sumN N (fun j => Phi s j * Phi u j) * c_w u := by
    intro u
    calc
      sumN N (fun j => (Phi u j * c_w u) * Phi s j)
          = sumN N (fun j => (Phi s j * Phi u j) * c_w u) := by
            apply sumN_ext
            intro j hj
            ring
      _ = sumN N (fun j => Phi s j * Phi u j) * c_w u := by
            exact sumN_scale_r N (c_w u) (fun j => Phi s j * Phi u j)
  have hD :
      sumN S_cnt (fun u => sumN N (fun j => (Phi u j * c_w u) * Phi s j)) =
        sumN S_cnt
          (fun u => sumN N (fun j => Phi s j * Phi u j) * c_w u) := by
    apply sumN_ext
    intro u hu
    exact hC u
  calc
    inv_sN * sumN N (fun j => w_vec j * Phi s j)
        = inv_sN * (inv_sN * sumN N
            (fun j => sumN S_cnt (fun u => Phi u j * c_w u) * Phi s j)) := by
          rw [hL1]
    _ = (inv_sN * inv_sN) * sumN N
            (fun j => sumN S_cnt (fun u => Phi u j * c_w u) * Phi s j) := by
          ring
    _ = (inv_sN * inv_sN) * sumN N
            (fun j => sumN S_cnt (fun u => (Phi u j * c_w u) * Phi s j)) := by
          rw [hA]
    _ = (inv_sN * inv_sN) * sumN S_cnt
            (fun u => sumN N (fun j => (Phi u j * c_w u) * Phi s j)) := by
          rw [hB]
    _ = (inv_sN * inv_sN) * sumN S_cnt
            (fun u => sumN N (fun j => Phi s j * Phi u j) * c_w u) := by
          rw [hD]
    _ = sumN S_cnt
            (fun u => (inv_sN * inv_sN) *
              (sumN N (fun j => Phi s j * Phi u j) * c_w u)) := by
          exact (sumN_scale_l S_cnt (inv_sN * inv_sN)
            (fun u => sumN N (fun j => Phi s j * Phi u j) * c_w u)).symm
    _ = sumN S_cnt
            (fun u => gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
          apply sumN_ext
          intro u hu
          unfold gram_from_Phi
          ring

end V0190Cert

end

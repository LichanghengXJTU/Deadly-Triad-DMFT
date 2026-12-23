import DMFTFoundations

noncomputable section
namespace V0238Cert
open DMFTFoundations

theorem v0238_ngq_step07_kernel_span_projection
    (N S_cnt : ℕ) (inv_sN : ℝ) (Phi : Mat) (w_vec c_w : Vec) (s : ℕ)
    (hw : ∀ j, j < N → w_vec j = inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) :
    inv_sN * sumN N (fun j => w_vec j * Phi s j)
      = sumN S_cnt (fun u => gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
  have h1 :
      sumN N (fun j => w_vec j * Phi s j)
        = inv_sN * sumN N (fun j => sumN S_cnt (fun u => Phi u j * c_w u) * Phi s j) := by
    rw [← sumN_scale_l N inv_sN
      (fun j => sumN S_cnt (fun u => Phi u j * c_w u) * Phi s j)]
    apply sumN_ext
    intro j hj
    rw [hw j hj]
    ring
  have h2 :
      sumN N (fun j => sumN S_cnt (fun u => Phi u j * c_w u) * Phi s j)
        = sumN N (fun j => sumN S_cnt (fun u => (Phi u j * c_w u) * Phi s j)) := by
    apply sumN_ext
    intro j hj
    rw [← sumN_scale_r S_cnt (Phi s j) (fun u => Phi u j * c_w u)]
  have h3 :
      sumN N (fun j => sumN S_cnt (fun u => (Phi u j * c_w u) * Phi s j))
        = sumN S_cnt (fun u => sumN N (fun j => (Phi u j * c_w u) * Phi s j)) :=
    sumN_comm N S_cnt (fun j u => (Phi u j * c_w u) * Phi s j)
  have h4 :
      sumN S_cnt (fun u => sumN N (fun j => (Phi u j * c_w u) * Phi s j))
        = sumN S_cnt (fun u => sumN N (fun j => (Phi s j * Phi u j) * c_w u)) := by
    apply sumN_ext
    intro u hu
    apply sumN_ext
    intro j hj
    ring
  have h5 :
      sumN S_cnt (fun u => sumN N (fun j => (Phi s j * Phi u j) * c_w u))
        = sumN S_cnt (fun u => sumN N (fun j => Phi s j * Phi u j) * c_w u) := by
    apply sumN_ext
    intro u hu
    rw [sumN_scale_r N (c_w u) (fun j => Phi s j * Phi u j)]
  have hN :
      sumN N (fun j => w_vec j * Phi s j)
        = inv_sN * sumN S_cnt
            (fun u => sumN N (fun j => Phi s j * Phi u j) * c_w u) := by
    calc
      sumN N (fun j => w_vec j * Phi s j)
          = inv_sN * sumN N
              (fun j => sumN S_cnt (fun u => Phi u j * c_w u) * Phi s j) := h1
      _ = inv_sN * sumN N
              (fun j => sumN S_cnt (fun u => (Phi u j * c_w u) * Phi s j)) := by
            rw [h2]
      _ = inv_sN * sumN S_cnt
              (fun u => sumN N (fun j => (Phi u j * c_w u) * Phi s j)) := by
            rw [h3]
      _ = inv_sN * sumN S_cnt
              (fun u => sumN N (fun j => (Phi s j * Phi u j) * c_w u)) := by
            rw [h4]
      _ = inv_sN * sumN S_cnt
              (fun u => sumN N (fun j => Phi s j * Phi u j) * c_w u) := by
            rw [h5]
  calc
    inv_sN * sumN N (fun j => w_vec j * Phi s j)
        = inv_sN * (inv_sN * sumN S_cnt
            (fun u => sumN N (fun j => Phi s j * Phi u j) * c_w u)) := by
          rw [hN]
    _ = (inv_sN * inv_sN) * sumN S_cnt
            (fun u => sumN N (fun j => Phi s j * Phi u j) * c_w u) := by
          ring
    _ = sumN S_cnt
            (fun u => (inv_sN * inv_sN) *
              (sumN N (fun j => Phi s j * Phi u j) * c_w u)) := by
          rw [← sumN_scale_l S_cnt (inv_sN * inv_sN)
            (fun u => sumN N (fun j => Phi s j * Phi u j) * c_w u)]
    _ = sumN S_cnt
            (fun u => gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
          apply sumN_ext
          intro u hu
          unfold gram_from_Phi
          ring

end V0238Cert

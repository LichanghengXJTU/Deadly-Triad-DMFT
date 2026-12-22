import DMFTFoundations
noncomputable section
namespace V0100Cert
open DMFTFoundations

theorem v0100_ngq_step07_kernel_span_projection
    (N S_cnt : ℕ) (inv_sN : ℝ) (Phi : Mat) (w_vec c_w : Vec) (s : ℕ)
    (hrep : ∀ j, j < N → w_vec j = inv_sN * sumN S_cnt (fun u => c_w u * Phi u j)) :
    inv_sN * sumN N (fun j => w_vec j * Phi s j)
      = sumN S_cnt (fun u => gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
  have hA :
      sumN N (fun j => w_vec j * Phi s j)
        = sumN N (fun j => inv_sN * (sumN S_cnt (fun u => c_w u * Phi u j) * Phi s j)) := by
    apply sumN_ext
    intro j hj
    rw [hrep j hj]
    ring
  have hC :
      sumN N (fun j => (sumN S_cnt (fun u => c_w u * Phi u j)) * Phi s j)
        = sumN N (fun j => sumN S_cnt (fun u => (c_w u * Phi u j) * Phi s j)) := by
    apply sumN_ext
    intro j hj
    exact (sumN_scale_r S_cnt (Phi s j) (fun u => c_w u * Phi u j)).symm
  have hD :
      sumN N (fun j => sumN S_cnt (fun u => (c_w u * Phi u j) * Phi s j))
        = sumN S_cnt (fun u => sumN N (fun j => (c_w u * Phi u j) * Phi s j)) := by
    exact sumN_comm N S_cnt (fun j u => (c_w u * Phi u j) * Phi s j)
  have hE :
      sumN S_cnt (fun u => sumN N (fun j => (c_w u * Phi u j) * Phi s j))
        = sumN S_cnt (fun u => c_w u * sumN N (fun j => Phi s j * Phi u j)) := by
    apply sumN_ext
    intro u hu
    have hE1 :
        sumN N (fun j => (c_w u * Phi u j) * Phi s j)
          = sumN N (fun j => c_w u * (Phi s j * Phi u j)) := by
      apply sumN_ext
      intro j hj
      ring
    rw [hE1]
    exact sumN_scale_l N (c_w u) (fun j => Phi s j * Phi u j)
  have hsum :
      sumN N (fun j => w_vec j * Phi s j)
        = inv_sN * sumN S_cnt (fun u => c_w u * sumN N (fun j => Phi s j * Phi u j)) := by
    calc
      sumN N (fun j => w_vec j * Phi s j)
          = sumN N (fun j => inv_sN * ((sumN S_cnt (fun u => c_w u * Phi u j)) * Phi s j)) := hA
      _ = inv_sN * sumN N (fun j => (sumN S_cnt (fun u => c_w u * Phi u j)) * Phi s j) := by
            exact sumN_scale_l N inv_sN
              (fun j => (sumN S_cnt (fun u => c_w u * Phi u j)) * Phi s j)
      _ = inv_sN * sumN N (fun j => sumN S_cnt (fun u => (c_w u * Phi u j) * Phi s j)) := by
            rw [hC]
      _ = inv_sN * sumN S_cnt (fun u => sumN N (fun j => (c_w u * Phi u j) * Phi s j)) := by
            rw [hD]
      _ = inv_sN * sumN S_cnt (fun u => c_w u * sumN N (fun j => Phi s j * Phi u j)) := by
            rw [hE]
  calc
    inv_sN * sumN N (fun j => w_vec j * Phi s j)
        = inv_sN * (inv_sN * sumN S_cnt
            (fun u => c_w u * sumN N (fun j => Phi s j * Phi u j))) := by
          rw [hsum]
    _ = (inv_sN * inv_sN) * sumN S_cnt
          (fun u => c_w u * sumN N (fun j => Phi s j * Phi u j)) := by
          ring
    _ = sumN S_cnt (fun u => (inv_sN * inv_sN) *
          (c_w u * sumN N (fun j => Phi s j * Phi u j))) := by
          exact (sumN_scale_l S_cnt (inv_sN * inv_sN)
            (fun u => c_w u * sumN N (fun j => Phi s j * Phi u j))).symm
    _ = sumN S_cnt (fun u => gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
          apply sumN_ext
          intro u hu
          unfold gram_from_Phi
          ring

end V0100Cert
end

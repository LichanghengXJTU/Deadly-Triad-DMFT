import DMFTFoundations
noncomputable section
namespace V0191Cert
open DMFTFoundations

theorem v0191_ngq_step07_kernel_span_projection
    (N S_cnt : ℕ) (inv_sN : ℝ) (Phi : Mat) (w_vec c_w : Vec) (s : ℕ)
    (hw : ∀ j, j < N → w_vec j = inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) :
    inv_sN * sumN N (fun j => w_vec j * Phi s j)
      = sumN S_cnt (fun u => gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
  have hsum1 :
      sumN N (fun j => w_vec j * Phi s j)
        = sumN N (fun j => (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j) := by
    apply sumN_ext
    intro j hj
    rw [hw j hj]
  have hsum2 :
      sumN N (fun j => (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j)
        = sumN N (fun j => inv_sN * sumN S_cnt (fun u => (Phi u j * c_w u) * Phi s j)) := by
    apply sumN_ext
    intro j hj
    have hscale := sumN_scale_r S_cnt (Phi s j) (fun u => Phi u j * c_w u)
    rw [hscale]
    ring
  have hsum3 :
      sumN N (fun j => inv_sN * sumN S_cnt (fun u => (Phi u j * c_w u) * Phi s j))
        = inv_sN * sumN N (fun j => sumN S_cnt (fun u => (Phi u j * c_w u) * Phi s j)) := by
    exact sumN_scale_l N inv_sN (fun j => sumN S_cnt (fun u => (Phi u j * c_w u) * Phi s j))
  have hcomm :
      sumN N (fun j => sumN S_cnt (fun u => (Phi u j * c_w u) * Phi s j))
        = sumN S_cnt (fun u => sumN N (fun j => (Phi u j * c_w u) * Phi s j)) := by
    exact sumN_comm N S_cnt (fun j u => (Phi u j * c_w u) * Phi s j)
  have hinner :
      sumN S_cnt (fun u => sumN N (fun j => (Phi u j * c_w u) * Phi s j))
        = sumN S_cnt (fun u => (sumN N (fun j => Phi s j * Phi u j)) * c_w u) := by
    apply sumN_ext
    intro u hu
    have hinner_j :
        sumN N (fun j => (Phi u j * c_w u) * Phi s j)
          = sumN N (fun j => (Phi s j * Phi u j) * c_w u) := by
      apply sumN_ext
      intro j hj
      ring
    rw [hinner_j]
    exact sumN_scale_r N (c_w u) (fun j => Phi s j * Phi u j)
  calc
    inv_sN * sumN N (fun j => w_vec j * Phi s j)
        = inv_sN * sumN N (fun j => (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j) := by
            rw [hsum1]
    _ = inv_sN * sumN N (fun j => inv_sN * sumN S_cnt (fun u => (Phi u j * c_w u) * Phi s j)) := by
            rw [hsum2]
    _ = inv_sN * (inv_sN * sumN N (fun j => sumN S_cnt (fun u => (Phi u j * c_w u) * Phi s j))) := by
            rw [hsum3]
    _ = (inv_sN * inv_sN) * sumN S_cnt (fun u => sumN N (fun j => (Phi u j * c_w u) * Phi s j)) := by
            rw [hcomm]
            ring
    _ = (inv_sN * inv_sN) * sumN S_cnt (fun u => (sumN N (fun j => Phi s j * Phi u j)) * c_w u) := by
            rw [hinner]
    _ = sumN S_cnt (fun u => (inv_sN * inv_sN) * ((sumN N (fun j => Phi s j * Phi u j)) * c_w u)) := by
            exact (sumN_scale_l S_cnt (inv_sN * inv_sN)
              (fun u => (sumN N (fun j => Phi s j * Phi u j)) * c_w u)).symm
    _ = sumN S_cnt (fun u => gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
            apply sumN_ext
            intro u hu
            unfold gram_from_Phi
            ring
end V0191Cert
end

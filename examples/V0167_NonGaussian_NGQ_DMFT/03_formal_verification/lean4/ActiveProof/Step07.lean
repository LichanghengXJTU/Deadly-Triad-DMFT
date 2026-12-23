import DMFTFoundations

noncomputable section

namespace V0167Cert

open DMFTFoundations

theorem v0167_ngq_step07_kernel_span_projection
    (N S_cnt : ℕ) (inv_sN : ℝ) (Phi : Mat) (w_vec c_w : Vec) (s : ℕ)
    (hw : ∀ j, w_vec j = inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) :
    inv_sN * sumN N (fun j => w_vec j * Phi s j) =
      sumN S_cnt (fun u => gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
  have hInner :
      sumN N (fun j => w_vec j * Phi s j)
        = sumN N (fun j => inv_sN * (sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j) := by
    apply sumN_ext
    intro j _
    simpa [hw j]
  have hMove :
      sumN N (fun j => inv_sN * (sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j)
        = inv_sN * sumN N (fun j => (sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j) := by
    calc
      sumN N (fun j => inv_sN * (sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j)
          = sumN N (fun j => inv_sN * ((sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j)) := by
              apply sumN_ext
              intro j _
              ring
      _ = inv_sN * sumN N (fun j => (sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j) := by
              rw [sumN_scale_l]
  have hPullPhi :
      sumN N (fun j => (sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j)
        = sumN N (fun j => sumN S_cnt (fun u => (Phi u j * c_w u) * Phi s j)) := by
    apply sumN_ext
    intro j _
    exact (sumN_scale_r S_cnt (Phi s j) (fun u => Phi u j * c_w u)).symm
  have hCommute :
      sumN N (fun j => sumN S_cnt (fun u => (Phi u j * c_w u) * Phi s j))
        = sumN S_cnt (fun u => sumN N (fun j => (Phi u j * c_w u) * Phi s j)) := by
    exact sumN_comm N S_cnt (fun j u => (Phi u j * c_w u) * Phi s j)
  have hGram :
      sumN S_cnt (fun u => sumN N (fun j => (Phi u j * c_w u) * Phi s j))
        = sumN S_cnt (fun u => (sumN N (fun j => Phi s j * Phi u j)) * c_w u) := by
    apply sumN_ext
    intro u _
    calc
      sumN N (fun j => (Phi u j * c_w u) * Phi s j)
          = sumN N (fun j => (Phi s j * Phi u j) * c_w u) := by
              apply sumN_ext
              intro j _
              ring
      _ = (sumN N (fun j => Phi s j * Phi u j)) * c_w u := by
              exact sumN_scale_r N (c_w u) (fun j => Phi s j * Phi u j)
  calc
    inv_sN * sumN N (fun j => w_vec j * Phi s j)
        = inv_sN * sumN N (fun j => inv_sN * (sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j) := by
            rw [hInner]
    _ = inv_sN * (inv_sN * sumN N (fun j => (sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j)) := by
            rw [hMove]
    _ = inv_sN * (inv_sN * sumN N (fun j => sumN S_cnt (fun u => (Phi u j * c_w u) * Phi s j))) := by
            rw [hPullPhi]
    _ = inv_sN * (inv_sN * sumN S_cnt (fun u => sumN N (fun j => (Phi u j * c_w u) * Phi s j))) := by
            rw [hCommute]
    _ = inv_sN * (inv_sN * sumN S_cnt (fun u => (sumN N (fun j => Phi s j * Phi u j)) * c_w u)) := by
            rw [hGram]
    _ = sumN S_cnt (fun u => gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
            have hMul :
                inv_sN * (inv_sN * sumN S_cnt (fun u => (sumN N (fun j => Phi s j * Phi u j)) * c_w u))
                  = (inv_sN * inv_sN) * sumN S_cnt (fun u => (sumN N (fun j => Phi s j * Phi u j)) * c_w u) := by
                    ring
            rw [hMul]
            rw [← sumN_scale_l]
            apply sumN_ext
            intro u _
            unfold gram_from_Phi
            ring

end V0167Cert

import DMFTFoundations

noncomputable section

namespace V0033Cert

open DMFTFoundations

theorem v0033_ngq_step07_kernel_span_projection
    (N S_cnt : ℕ) (inv_sN : ℝ) (Phi : Mat) (s : ℕ)
    (c_w : ℕ → ℝ) (w_vec : Vec)
    (hw : ∀ j, w_vec j = inv_sN * sumN S_cnt (fun u => c_w u * Phi u j)) :
    inv_sN * sumN N (fun j => w_vec j * Phi s j)
      = sumN S_cnt (fun u => gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
  have h1 : sumN N (fun j => w_vec j * Phi s j)
      = sumN N (fun j => (inv_sN * sumN S_cnt (fun u => c_w u * Phi u j)) * Phi s j) := by
    apply sumN_ext
    intro j hj
    rw [hw j]
  have h2a : sumN N (fun j => (inv_sN * sumN S_cnt (fun u => c_w u * Phi u j)) * Phi s j)
      = sumN N (fun j => inv_sN * (sumN S_cnt (fun u => c_w u * Phi u j) * Phi s j)) := by
    apply sumN_ext
    intro j hj
    ring
  have h2b : sumN N (fun j => inv_sN * (sumN S_cnt (fun u => c_w u * Phi u j) * Phi s j))
      = inv_sN * sumN N (fun j => sumN S_cnt (fun u => c_w u * Phi u j) * Phi s j) :=
    sumN_scale_l N inv_sN (fun j => sumN S_cnt (fun u => c_w u * Phi u j) * Phi s j)
  have h3 : ∀ j,
      sumN S_cnt (fun u => c_w u * Phi u j) * Phi s j
        = sumN S_cnt (fun u => (c_w u * Phi u j) * Phi s j) := by
    intro j
    exact (sumN_scale_r S_cnt (Phi s j) (fun u => c_w u * Phi u j)).symm
  have h4 : sumN N (fun j => sumN S_cnt (fun u => c_w u * Phi u j) * Phi s j)
      = sumN N (fun j => sumN S_cnt (fun u => (c_w u * Phi u j) * Phi s j)) := by
    apply sumN_ext
    intro j hj
    exact h3 j
  have h5 : sumN N (fun j => sumN S_cnt (fun u => (c_w u * Phi u j) * Phi s j))
      = sumN S_cnt (fun u => sumN N (fun j => (c_w u * Phi u j) * Phi s j)) :=
    sumN_comm N S_cnt (fun j u => (c_w u * Phi u j) * Phi s j)
  have h6 : ∀ u,
      sumN N (fun j => (c_w u * Phi u j) * Phi s j)
        = c_w u * sumN N (fun j => Phi s j * Phi u j) := by
    intro u
    have h6a : sumN N (fun j => (c_w u * Phi u j) * Phi s j)
        = sumN N (fun j => c_w u * (Phi u j * Phi s j)) := by
      apply sumN_ext
      intro j hj
      ring
    have h6b : sumN N (fun j => c_w u * (Phi u j * Phi s j))
        = c_w u * sumN N (fun j => Phi u j * Phi s j) :=
      sumN_scale_l N (c_w u) (fun j => Phi u j * Phi s j)
    have h6c : sumN N (fun j => Phi u j * Phi s j)
        = sumN N (fun j => Phi s j * Phi u j) := by
      apply sumN_ext
      intro j hj
      ring
    rw [h6a, h6b, h6c]
  have h7 : sumN S_cnt (fun u => sumN N (fun j => (c_w u * Phi u j) * Phi s j))
      = sumN S_cnt (fun u => c_w u * sumN N (fun j => Phi s j * Phi u j)) := by
    apply sumN_ext
    intro u hu
    exact h6 u
  have hD : sumN N (fun j => sumN S_cnt (fun u => c_w u * Phi u j) * Phi s j)
      = sumN S_cnt (fun u => c_w u * sumN N (fun j => Phi s j * Phi u j)) := by
    rw [h4, h5, h7]
  calc
    inv_sN * sumN N (fun j => w_vec j * Phi s j)
        = inv_sN * sumN N (fun j => (inv_sN * sumN S_cnt (fun u => c_w u * Phi u j)) * Phi s j) := by
            rw [h1]
    _ = inv_sN * sumN N (fun j => inv_sN * (sumN S_cnt (fun u => c_w u * Phi u j) * Phi s j)) := by
            rw [h2a]
    _ = inv_sN * (inv_sN * sumN N (fun j => sumN S_cnt (fun u => c_w u * Phi u j) * Phi s j)) := by
            rw [h2b]
    _ = (inv_sN * inv_sN) * sumN N (fun j => sumN S_cnt (fun u => c_w u * Phi u j) * Phi s j) := by
            rw [← mul_assoc]
    _ = (inv_sN * inv_sN) * sumN S_cnt (fun u => c_w u * sumN N (fun j => Phi s j * Phi u j)) := by
            rw [hD]
    _ = sumN S_cnt (fun u => (inv_sN * inv_sN) * (c_w u * sumN N (fun j => Phi s j * Phi u j))) := by
            exact (sumN_scale_l S_cnt (inv_sN * inv_sN)
              (fun u => c_w u * sumN N (fun j => Phi s j * Phi u j))).symm
    _ = sumN S_cnt (fun u => gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
            apply sumN_ext
            intro u hu
            unfold gram_from_Phi
            ring

end V0033Cert

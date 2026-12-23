import DMFTFoundations

noncomputable section

namespace V0223Cert

open DMFTFoundations

theorem v0223_ngq_step07_kernel_span_projection
    (N S_cnt s : ℕ) (inv_sN : ℝ) (Phi : Mat) (c_w w_vec : Vec)
    (hw : ∀ j, w_vec j = inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) :
    inv_sN * sumN N (fun j => w_vec j * Phi s j)
      = sumN S_cnt (fun u => gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
  have hsub :
      sumN N (fun j => w_vec j * Phi s j)
        = sumN N (fun j => (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j) := by
    apply sumN_ext
    intro j hj
    rw [hw j]
  have hfactor :
      sumN N (fun j => (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j)
        = inv_sN * sumN N (fun j => (sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j) := by
    have hpoint :
        sumN N (fun j => (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j)
          = sumN N (fun j => inv_sN * ((sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j)) := by
      apply sumN_ext
      intro j hj
      ring
    rw [hpoint, sumN_scale_l]
  have hinside :
      sumN N (fun j => (sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j)
        = sumN N (fun j => sumN S_cnt (fun u => (Phi u j * c_w u) * Phi s j)) := by
    apply sumN_ext
    intro j hj
    exact (sumN_scale_r S_cnt (Phi s j) (fun u => Phi u j * c_w u)).symm
  have hswap :
      sumN N (fun j => sumN S_cnt (fun u => (Phi u j * c_w u) * Phi s j))
        = sumN S_cnt (fun u => sumN N (fun j => (Phi u j * c_w u) * Phi s j)) := by
    exact sumN_comm N S_cnt (fun j u => (Phi u j * c_w u) * Phi s j)
  have hinner :
      ∀ u, sumN N (fun j => (Phi u j * c_w u) * Phi s j)
        = sumN N (fun j => Phi s j * Phi u j) * c_w u := by
    intro u
    have hswapterm :
        sumN N (fun j => (Phi u j * c_w u) * Phi s j)
          = sumN N (fun j => (Phi s j * Phi u j) * c_w u) := by
      apply sumN_ext
      intro j hj
      ring
    rw [hswapterm]
    exact sumN_scale_r N (c_w u) (fun j => Phi s j * Phi u j)
  have hsum :
      sumN S_cnt (fun u => sumN N (fun j => (Phi u j * c_w u) * Phi s j))
        = sumN S_cnt (fun u => sumN N (fun j => Phi s j * Phi u j) * c_w u) := by
    apply sumN_ext
    intro u hu
    exact hinner u
  have hfinal :
      inv_sN * (inv_sN * sumN S_cnt (fun u => sumN N (fun j => Phi s j * Phi u j) * c_w u))
        = sumN S_cnt (fun u => gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
    have hrhs :
        sumN S_cnt (fun u => gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u)
          = sumN S_cnt (fun u => (inv_sN * inv_sN) *
              (sumN N (fun j => Phi s j * Phi u j) * c_w u)) := by
      apply sumN_ext
      intro u hu
      unfold gram_from_Phi
      ring
    rw [hrhs, sumN_scale_l]
    ring
  calc
    inv_sN * sumN N (fun j => w_vec j * Phi s j)
        = inv_sN * sumN N (fun j => (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j) := by
            rw [hsub]
    _ = inv_sN * (inv_sN * sumN N (fun j => (sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j)) := by
            rw [hfactor]
    _ = inv_sN * (inv_sN * sumN N (fun j => sumN S_cnt (fun u => (Phi u j * c_w u) * Phi s j))) := by
            rw [hinside]
    _ = inv_sN * (inv_sN * sumN S_cnt (fun u => sumN N (fun j => (Phi u j * c_w u) * Phi s j))) := by
            rw [hswap]
    _ = inv_sN * (inv_sN * sumN S_cnt (fun u => sumN N (fun j => Phi s j * Phi u j) * c_w u)) := by
            rw [hsum]
    _ = sumN S_cnt (fun u => gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := hfinal

end V0223Cert

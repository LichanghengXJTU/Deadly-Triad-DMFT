import DMFTFoundations

namespace V0239Cert
open DMFTFoundations

-- V0239 D / M critic learned, actor learned. Apply per role and sector-time entry.
-- A,M,D are the two-visit kernels for alpha-alpha, beta-alpha and beta-beta. The state sums and signed coefficients are included.
-- For the opposite mixed contraction, kernel symmetry interchanges the two state labels. Both path indices remain until sumN_comm.
-- d is the dual Gram entry. B*Q sums the beta-beta kernel over the full path.
theorem v0239_step06_macro_action_three_part_split (P : ℕ) (A M D : Mat) (B H U Q h u d LH LU LQ : ℝ)
  (hH : H = h) (hU : U = u) (hQ : B * Q = sumN P (fun p => sumN P (D p))) :
  B*(LH*H/2+LU*U+LQ*Q/2) - B*(LH*h/2+LU*u+Q*d/2) +
    sumN P (fun p => (-H/2) * sumN P (A p) + (-U) * sumN P (M p)
                     + (-LQ/2) * sumN P (D p)) =
    sumN P (fun p => (-h/2) * sumN P (A p) + (-u/2) * sumN P (M p)
                     + (-u/2) * sumN P (fun q => M q p)
                     + (-d/2) * sumN P (D p)) := by
  subst H
  subst U
  have hM : sumN P (fun p => sumN P (M p)) = sumN P (fun p => sumN P (fun q => M q p)) := sumN_comm P P M
  simp only [sumN_plus, sumN_scale_l, ← hQ, ← hM]
  ring

end V0239Cert

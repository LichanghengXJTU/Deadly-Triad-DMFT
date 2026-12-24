From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

(* V0214 D / I critic learned, actor learned. Apply per role and sector-time entry. *)
(* A,M,D are the two-visit kernels for alpha-alpha, beta-alpha and beta-beta. The state sums and signed coefficients are included. *)
(* For the opposite mixed contraction, kernel symmetry interchanges the two state labels. Both path indices remain until sumN_comm. *)
(* d is the dual Gram entry. B*Q sums the beta-beta kernel over the full path. *)
Theorem v0214_step06_macro_action_three_part_split :
  forall (P:nat) (A M D:Mat) (B H U Q h u d LH LU LQ:R),
  H=h -> U=u -> B*Q=sumN P (fun p => sumN P (D p)) ->
  B*(LH*H/2+LU*U+LQ*Q/2) - B*(LH*h/2+LU*u+Q*d/2) +
    sumN P (fun p => (-H/2) * sumN P (A p) + (-U) * sumN P (M p)
                     + (-LQ/2) * sumN P (D p)) =
    sumN P (fun p => (-h/2) * sumN P (A p) + (-u/2) * sumN P (M p)
                     + (-u/2) * sumN P (fun q => M q p)
                     + (-d/2) * sumN P (D p)).
Proof.
  intros P A M D B H U Q h u d LH LU LQ hH hU hQ.
  subst H. subst U.
  repeat rewrite sumN_plus.
  repeat rewrite sumN_scale_l.
  pose proof (sumN_comm P P M) as hM.
  change (sumN P (fun p => sumN P (M p)) = sumN P (fun p => sumN P (fun q => M q p))) in hM.
  rewrite <- hM, <- hQ.
  field.
Qed.

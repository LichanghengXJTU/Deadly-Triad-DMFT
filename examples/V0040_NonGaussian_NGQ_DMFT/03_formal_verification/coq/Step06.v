From Coq Require Import Reals Lra Psatz.
Open Scope R_scope.

Definition ngq_D (z j g : R) : R := z - g * j.

Definition ngq_spair_b (z j g lam : R) : R :=
  (1 / 2) * (z * z / g) - z * j + (1 / 2) * (g * j * j) + lam * ngq_D z j g.

Definition ngq_sac_b (z j g lam ldet : R) : R :=
  - lam * ngq_D z j g + (1 / 2) * ldet.

Definition ngq_scent_b (z j g ldet : R) : R :=
  (1 / 2) * (ngq_D z j g * ngq_D z j g / g) + (1 / 2) * ldet.

Definition ngq_sga_b (z j g ldet t : R) : R :=
  ngq_scent_b z j g ldet + t.

Theorem v0040_ngq_step06_weighted_macro_split :
  forall (z1 z2 j1 j2 g lam1 lam2 ldet t1 t2 : R),
    g <> 0 ->
    and
      ( ngq_spair_b z1 j1 g lam1 + ngq_spair_b z2 j2 g lam2
        + (ngq_sac_b z1 j1 g lam1 ldet + ngq_sac_b z2 j2 g lam2 ldet)
        = ngq_scent_b z1 j1 g ldet + ngq_scent_b z2 j2 g ldet )
      ( ngq_spair_b z1 j1 g lam1 + ngq_spair_b z2 j2 g lam2
        + (ngq_sac_b z1 j1 g lam1 ldet + ngq_sac_b z2 j2 g lam2 ldet)
        + (t1 + t2)
        = ngq_sga_b z1 j1 g ldet t1 + ngq_sga_b z2 j2 g ldet t2 ).
Proof.
  intros z1 z2 j1 j2 g lam1 lam2 ldet t1 t2 Hg.
  split.
  - unfold ngq_spair_b.
    unfold ngq_sac_b.
    unfold ngq_scent_b.
    unfold ngq_D.
    field; repeat split; try assumption; try lra; try nra.
  - unfold ngq_spair_b.
    unfold ngq_sac_b.
    unfold ngq_sga_b.
    unfold ngq_scent_b.
    unfold ngq_D.
    field; repeat split; try assumption; try lra; try nra.
Qed.

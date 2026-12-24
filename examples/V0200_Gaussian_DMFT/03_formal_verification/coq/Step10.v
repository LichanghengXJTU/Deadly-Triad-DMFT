From Coq Require Import Reals Lra Psatz FunctionalExtensionality.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

(* X and G below are separately centered charge and batch-increment rows.
   With normalized weights, the weighted products are covariance entries. *)
Definition Step10_push (D : nat) (L X : Mat) : Mat :=
  fun q i => sumN D (fun j => L i j * X q j).
Definition Step10_moment (Q : nat) (w : Vec) (X Y : Mat) : Mat :=
  fun i k => sumN Q (fun q => w q * (X q i * Y q k)).

Lemma Step10_left (D Q : nat) (w : Vec) (L X Y : Mat) :
  Step10_moment Q w (Step10_push D L X) Y =
    mat_mul D L (Step10_moment Q w X Y).
Proof.
  apply functional_extensionality. intro i. apply functional_extensionality. intro k.
  unfold Step10_moment, Step10_push, mat_mul.
  transitivity (sumN Q (fun q => sumN D (fun j => L i j * (w q * (X q j * Y q k))))).
  - apply sumN_ext. intros q _. rewrite <- sumN_scale_r, <- sumN_scale_l.
    apply sumN_ext. intros j _. ring.
  - rewrite sumN_comm. apply sumN_ext. intros j _. rewrite sumN_scale_l. reflexivity.
Qed.

Lemma Step10_right (D Q : nat) (w : Vec) (L X Y : Mat) :
  Step10_moment Q w X (Step10_push D L Y) =
    mat_mul D (Step10_moment Q w X Y) (mat_trans L).
Proof.
  apply functional_extensionality. intro i. apply functional_extensionality. intro k.
  unfold Step10_moment, Step10_push, mat_mul, mat_trans.
  transitivity (sumN Q (fun q => sumN D (fun j => w q * (X q i * Y q j) * L k j))).
  - apply sumN_ext. intros q _. rewrite <- sumN_scale_l, <- sumN_scale_l.
    apply sumN_ext. intros j _. ring.
  - rewrite sumN_comm. apply sumN_ext. intros j _. rewrite sumN_scale_r. reflexivity.
Qed.

Lemma Step10_transpose (Q : nat) (w : Vec) (X Y : Mat) :
  Step10_moment Q w Y X = mat_trans (Step10_moment Q w X Y).
Proof.
  apply functional_extensionality. intro i. apply functional_extensionality. intro k.
  unfold Step10_moment, mat_trans. apply sumN_ext. intros q _. ring.
Qed.

Lemma Step10_residual :
  forall (D i k : nat) (L J P C GG : Mat) (scale : R),
    (forall r s, (r < D)%nat -> (s < D)%nat -> P r s = P s r) ->
    let T := mat_add L J in
    let defect := mat_sub (mat_scale scale C) (mat_mul D P (mat_trans J)) in
    let Sigma := mat_add (mat_sub (mat_scale scale GG) (mat_mul D (mat_mul D J P) (mat_trans J)))
                  (mat_add (mat_mul D L defect) (mat_mul D (mat_trans defect) (mat_trans L))) in
    mat_mul D (mat_mul D L P) (mat_trans L) i k +
      scale * (mat_mul D L C i k + mat_mul D (mat_trans C) (mat_trans L) i k + GG i k) =
    mat_mul D (mat_mul D T P) (mat_trans T) i k + Sigma i k.
Proof.
  intros D i k L J P C GG scale Hsym T defect Sigma.
  assert (Hleft : mat_mul D L defect i k =
       scale * mat_mul D L C i k - mat_mul D (mat_mul D L P) (mat_trans J) i k).
  { assert (Hassoc : mat_mul D L (mat_mul D P (mat_trans J)) i k =
                     mat_mul D (mat_mul D L P) (mat_trans J) i k)
        by exact (mat_mul_assoc D D D L P (mat_trans J) i k).
    rewrite <- Hassoc. unfold defect, mat_mul, mat_sub, mat_scale.
    rewrite <- sumN_scale_l, <- sumN_minus. apply sumN_ext. intros a _. ring. }
  assert (Hright : mat_mul D (mat_trans defect) (mat_trans L) i k =
       scale * mat_mul D (mat_trans C) (mat_trans L) i k -
       mat_mul D (mat_mul D J P) (mat_trans L) i k).
  { unfold mat_mul, mat_trans, defect, mat_sub, mat_scale, mat_mul, mat_trans.
    rewrite <- sumN_scale_l, <- sumN_minus. apply sumN_ext. intros a Ha.
    assert (Htr : sumN D (fun b => P a b * J i b) = sumN D (fun b => J i b * P b a)).
    { apply sumN_ext. intros b Hb. rewrite (Hsym a b Ha Hb). ring. }
    rewrite Htr. ring. }
  assert (Hsum : mat_mul D T P = mat_add (mat_mul D L P) (mat_mul D J P)).
  { apply functional_extensionality. intro a. apply functional_extensionality. intro b.
    exact (mat_mul_add_l D L J P a b). }
  assert (Htr : mat_trans T = mat_add (mat_trans L) (mat_trans J)) by reflexivity.
  unfold Sigma. rewrite Hsum, Htr, mat_mul_add_l, mat_mul_add_r, mat_mul_add_r.
  unfold mat_add, mat_sub, mat_scale. rewrite Hleft, Hright. ring.
Qed.


Lemma Step10_stationary :
  forall (S j : nat) (P dP : Mat) (q dq p0 : Vec),
    (j < S)%nat -> sumN S dq = 0 ->
    dq j = sumN S (fun k => dP k j * q k + P k j * dq k) ->
    sumN S (fun k => (mat_id j k - P k j + p0 j) * dq k) =
    sumN S (fun k => dP k j * q k).
Proof.
  intros S j P dP q dq p0 hj hm h.
  assert (hid : sumN S (fun k => mat_id j k * dq k) = dq j)
    by exact (mat_mul_id_l S (fun k _ => dq k) j j hj).
  rewrite sumN_plus in h.
  transitivity (sumN S (fun k => mat_id j k * dq k) -
        sumN S (fun k => P k j * dq k) + p0 j * sumN S dq).
  - rewrite <- sumN_minus, <- sumN_scale_l, <- sumN_plus.
    apply sumN_ext. intros k _. ring.
  - rewrite hid, h, hm. ring.
Qed.

Lemma Step10_quotients :
  forall (q dq base d dd : R), q <> 0 ->
    let interest := base/q in
    let ratio := d/q in
    dq*interest + q*(-interest*dq/q) = 0 /\
    dq*ratio + q*((dd-ratio*dq)/q) = dd.
Proof. intros q dq base d dd hq. cbv zeta. split; field; lra. Qed.

Lemma Step10_path_score :
  forall (B : nat) (q dq edge score W dW : Vec) (G dG : R),
    (forall b, q b <> 0) -> dW 0%nat = 0 ->
    (forall b, W (S b) = W b * q b * edge b) ->
    (forall b, dW (S b) = dW b * q b * edge b +
      W b * (dq b * edge b + q b * (edge b * score b))) ->
    dG * W B + G * dW B =
    W B * (dG + G * sumN B (fun b => dq b / q b + score b)).
Proof.
  intros B q dq edge score W dW G dG hq h0 hw hd.
  assert (h : dW B = W B * sumN B (fun b => dq b / q b + score b)).
  { induction B as [|b ih].
    - cbn [sumN]. rewrite h0. ring.
    - rewrite (hd b), (hw b), ih. cbn [sumN]. field. apply hq. }
  rewrite h. ring.
Qed.

Lemma Step10_product_batch :
  forall (B R i k : nat) (p : Vec) (g : Mat), (0 < B)%nat ->
    let diag := sumN R (fun a => p a * (g a i * g a k)) in
    let off := sumN R (fun a => sumN R (fun c => (p a * g a i) * (p c * g c k))) in
    let u := fun j => sumN R (fun a => p a * g a j) in
    (forall b c : nat, (if Nat.eq_dec b c then diag else off) =
        u i * u k + mat_id b c * (diag - u i * u k)) /\
    sumN B (fun b => sumN B (fun c => if Nat.eq_dec b c then diag else off)) / (INR B)^2 =
        diag / (INR B) + ((INR B) - 1) * (u i * u k) / (INR B).
Proof.
  intros B R i k p g hB. cbv zeta.
  rewrite <- sumN_mul_prod. split.
  - intros b c. unfold mat_id, kronecker_nat. destruct (Nat.eq_dec b c); ring.
  - rewrite sumN_diag_offdiag. field. apply not_0_INR. lia.
Qed.

Lemma Step10_center_batch :
  forall (S : nat) (p diag pair : Vec) (B meanprod : R), 0 < B ->
    sumN S (fun x => p x * (diag x / B + (B-1)*pair x/B)) - meanprod =
    sumN S (fun x => p x * ((diag x - pair x) / B)) + (sumN S (fun x => p x * pair x) - meanprod).
Proof.
  intros S p diag pair B meanprod hB.
  unfold Rminus. rewrite <- Rplus_assoc, <- sumN_plus.
  apply f_equal2; [|reflexivity]. apply sumN_ext. intros x _. field. lra.
Qed.

Theorem v0200_step10_closed_macro_evolution_and_symmetry :
  (forall etaPi etaMu lam x y g h : R,
    let a := (1-etaPi*lam)*x + etaPi*lam*y in
    let b := etaMu*x + (1-etaMu)*y in
    (a+g)*(b+h) = a*b + a*h + g*b + g*h /\
    (a+g)*(b+0) = a*b + g*b /\
    (a+g)^2 = a^2 + 2*a*g + g^2) /\
  (forall etaPi etaMu lam x y g mx my mg : R,
    ((1-etaPi*lam)*x+etaPi*lam*y+g) - ((1-etaPi*lam)*mx+etaPi*lam*my+mg) =
       (1-etaPi*lam)*(x-mx)+etaPi*lam*(y-my)+(g-mg) /\
    (etaMu*x+(1-etaMu)*y) - (etaMu*mx+(1-etaMu)*my) =
       etaMu*(x-mx)+(1-etaMu)*(y-my)) /\
  (forall (D Q i k : nat) (w : Vec) (L X G : Mat) (scale : R),
    let Y := Step10_push D L X in
    scale * Step10_moment Q w (mat_add Y G) (mat_add Y G) i k =
      scale * mat_mul D (mat_mul D L (Step10_moment Q w X X)) (mat_trans L) i k +
      scale * (mat_mul D L (Step10_moment Q w X G) i k +
        mat_mul D (mat_trans (Step10_moment Q w X G)) (mat_trans L) i k +
        Step10_moment Q w G G i k)) /\
  (forall (D B q i k : nat) (L X g : Mat), (0 < B)%nat ->
    let c_start := Step10_push D L X q in
    let h_step := fun b r => g b r / INR B in
    let C_B := acc_prefix B h_step in
    (c_start i + C_B i) * (c_start k + C_B k) =
      c_start i * c_start k + c_start i * C_B k + C_B i * c_start k +
      sumN B (fun b => acc_prefix b h_step i * h_step b k +
                       h_step b i * acc_prefix b h_step k + h_step b i * h_step b k)) /\
  (forall (L J : Mat),
    let A := mat_sub (mat_add L J) mat_id in
    mat_add mat_id A = mat_add L J) /\
  (forall (D i k : nat) (L J P C GG : Mat) (scale : R),
    (forall r s, (r < D)%nat -> (s < D)%nat -> P r s = P s r) ->
    let T := mat_add L J in
    let defect := mat_sub (mat_scale scale C) (mat_mul D P (mat_trans J)) in
    let Sigma := mat_add (mat_sub (mat_scale scale GG) (mat_mul D (mat_mul D J P) (mat_trans J)))
                  (mat_add (mat_mul D L defect) (mat_mul D (mat_trans defect) (mat_trans L))) in
    mat_mul D (mat_mul D L P) (mat_trans L) i k +
      scale * (mat_mul D L C i k + mat_mul D (mat_trans C) (mat_trans L) i k + GG i k) =
    mat_mul D (mat_mul D T P) (mat_trans T) i k + Sigma i k) /\
  (forall (S j : nat) (P dP : Mat) (q dq p0 : Vec),
    (j < S)%nat -> sumN S dq = 0 ->
    dq j = sumN S (fun k => dP k j * q k + P k j * dq k) ->
    sumN S (fun k => (mat_id j k - P k j + p0 j) * dq k) =
    sumN S (fun k => dP k j * q k)) /\
  (forall (q dq base d dd : R), q <> 0 ->
    let interest := base/q in
    let ratio := d/q in
    dq*interest + q*(-interest*dq/q) = 0 /\
    dq*ratio + q*((dd-ratio*dq)/q) = dd) /\
  (forall (B : nat) (q dq edge score W dW : Vec) (G dG : R),
    (forall b, q b <> 0) -> dW 0%nat = 0 ->
    (forall b, W (S b) = W b * q b * edge b) ->
    (forall b, dW (S b) = dW b * q b * edge b +
      W b * (dq b * edge b + q b * (edge b * score b))) ->
    dG * W B + G * dW B =
    W B * (dG + G * sumN B (fun b => dq b / q b + score b))) /\
  (forall (B R i k : nat) (p : Vec) (g : Mat), (0 < B)%nat ->
    let diag := sumN R (fun a => p a * (g a i * g a k)) in
    let off := sumN R (fun a => sumN R (fun c => (p a * g a i) * (p c * g c k))) in
    let u := fun j => sumN R (fun a => p a * g a j) in
    (forall b c : nat, (if Nat.eq_dec b c then diag else off) =
        u i * u k + mat_id b c * (diag - u i * u k)) /\
    sumN B (fun b => sumN B (fun c => if Nat.eq_dec b c then diag else off)) / (INR B)^2 =
        diag / (INR B) + ((INR B) - 1) * (u i * u k) / (INR B)) /\
  (forall (S : nat) (p diag pair : Vec) (B meanprod : R), 0 < B ->
    sumN S (fun x => p x * (diag x / B + (B-1)*pair x/B)) - meanprod =
    sumN S (fun x => p x * ((diag x - pair x) / B)) + (sumN S (fun x => p x * pair x) - meanprod)) /\
  (forall (D B : nat) (P A Q1 : Mat) (bbar : Vec) (i k : nat),
  (0 < B)%nat ->
  (i < D)%nat -> (k < D)%nat ->
    (forall r s, (r < D)%nat -> (s < D)%nat -> P r s = P s r) ->
  let B_r   := INR B in
  let R_mat := mat_mul D P (mat_trans A) in
  let APA   := mat_mul D (mat_mul D A P) (mat_trans A) in
  let bbT   := mat_outer bbar bbar in
  let I_p_A := mat_add mat_id A in
  let D_eff := fun r s => (1 / B_r) * (Q1 r s - bbT r s - APA r s) in
    (P i k + R_mat i k + mat_trans R_mat i k
   + (1 / B_r) * (Q1 i k - bbT i k) + ((B_r - 1) / B_r) * APA i k =
   mat_mul D (mat_mul D I_p_A P) (mat_trans I_p_A) i k + D_eff i k)
  /\
    (B = 1%nat ->
   mat_mul D (mat_mul D I_p_A P) (mat_trans I_p_A) i k + D_eff i k =
   P i k + mat_mul D P (mat_trans A) i k + mat_mul D A P i k + Q1 i k - bbT i k)) /\
  (forall (D : nat) (P A_dyn Sigma_step : Mat) (i k : nat),
  (i < D)%nat -> (k < D)%nat ->
  (forall r s, (r < D)%nat -> (s < D)%nat -> P r s = P s r) ->
  (forall r s, (r < D)%nat -> (s < D)%nat -> Sigma_step r s = Sigma_step s r) ->
  let P_next := mat_add (mat_mul D (mat_mul D A_dyn P) (mat_trans A_dyn)) Sigma_step in
  mat_trans P_next i k = P_next i k) /\
  (forall (S_cnt : nat) (p0 p1 : Vec)
  (mu0 mu1 : nat -> Vec) (W0 W1 : nat -> Mat) (i k : nat),
  sumN S_cnt (fun s => p0 s + p1 s) = 1 ->
  let cbar := fun r => sumN S_cnt (fun s => p0 s * mu0 s r + p1 s * mu1 s r) in
  sumN S_cnt (fun s =>
    p0 s * (W0 s i k + mu0 s i * mu0 s k) +
    p1 s * (W1 s i k + mu1 s i * mu1 s k)) - cbar i * cbar k =
  sumN S_cnt (fun s =>
    p0 s * (W0 s i k + (mu0 s i - cbar i) * (mu0 s k - cbar k)) +
    p1 s * (W1 s i k + (mu1 s i - cbar i) * (mu1 s k - cbar k)))) /\
  (forall (S_cnt N : nat) (inv_N : R) (Phi M1 M2 : Mat),
  let P1 := span_cov S_cnt N inv_N Phi M1 in
  let P2 := span_cov S_cnt N inv_N Phi M2 in
  let K  := gram_from_Phi N inv_N Phi in
  frob_inner N P1 P2 =
  sumN S_cnt (fun s1 => sumN S_cnt (fun s2 =>
    sumN S_cnt (fun t1 => sumN S_cnt (fun t2 =>
      K s1 t1 * M1 s1 s2 * K s2 t2 * M2 t1 t2))))) /\
  (forall (S_cnt N : nat) (inv_N : R) (Phi Psi M1 M2 : Mat),
    let P1 := span_cov_rect_base S_cnt N inv_N Phi Psi M1 in
    let P2 := span_cov_rect_base S_cnt N inv_N Phi Psi M2 in
    let K_L := gram_from_Phi N inv_N Phi in
    let K_R := gram_from_Phi N inv_N Psi in
    frob_inner N P1 P2 =
     sumN S_cnt (fun s1 => sumN S_cnt (fun s2 =>
       sumN S_cnt (fun t1 => sumN S_cnt (fun t2 =>
         K_L s1 t1 * M1 s1 s2 * K_R s2 t2 * M2 t1 t2))))).
Proof.
  split; [intros; cbv zeta; split; [ring|split; ring]|].
  split; [intros; split; ring|].
  split.
  - intros D Q i k w L X G scale Y.
    assert (H : Step10_moment Q w (mat_add Y G) (mat_add Y G) i k =
                  Step10_moment Q w Y Y i k + Step10_moment Q w Y G i k +
                  Step10_moment Q w G Y i k + Step10_moment Q w G G i k).
    { unfold Step10_moment, mat_add. rewrite <- !sumN_plus.
      apply sumN_ext. intros q _. ring. }
    rewrite H. unfold Y.
    rewrite Step10_right, Step10_left, Step10_left, Step10_right.
    rewrite (Step10_transpose Q w X G). ring.
  - split.
    + intros D B q i k L X g HB c_start h_step C_B.
      exact (eq37_markov_intra_batch_forward_backward_bridge_identity B c_start h_step i k).
    + split.
      * intros L J A.
        apply functional_extensionality. intro a. apply functional_extensionality. intro b.
        unfold A, mat_add, mat_sub. ring.
      * split; [exact Step10_residual|].
        split; [exact Step10_stationary|].
        split; [exact Step10_quotients|].
        split; [exact Step10_path_score|].
        split; [exact Step10_product_batch|].
        split; [exact Step10_center_batch|].
        split; [exact eq30_macroscopic_noise_covariance_evolution_equivalence|].
        split; [exact eq45_closed_canonical_covariance_lyapunov_symmetry|].
        split; [exact eq34_two_phase_state_conditional_total_covariance|].
        split; [exact eq32_highdim_frobenius_gram_isometry|].
        intros S_cnt N inv_N Phi Psi M1 M2.
        pose proof (eq48_quenched_quantile_damping_bessel_and_rect_gram 2%nat S_cnt N
          (fun _ => 0) (fun _ => 0) 1 1 inv_N Phi Psi M1 M2 (le_n 2)) as H.
        exact (proj2 (proj2 (proj2 H))).
Qed.

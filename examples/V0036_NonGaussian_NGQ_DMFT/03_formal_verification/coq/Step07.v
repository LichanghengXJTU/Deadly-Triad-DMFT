From Coq Require Import Reals Lra Psatz.
Open Scope R_scope.

Record Mat2 := mkMat2 { m11 : R; m12 : R; m21 : R; m22 : R }.
Record Vec2 := mkVec2 { v1 : R; v2 : R }.
Record State5 := mkState5 { s_cw : R; s_cpi : R; s_cmu : R; s_ceta : R; s_F : R }.

Definition mat_entry (A : Mat2) (i j : nat) : R :=
  match i with
  | O => match j with
         | O => m11 A
         | S O => m12 A
         | _ => 0
         end
  | S O => match j with
           | O => m21 A
           | S O => m22 A
           | _ => 0
           end
  | _ => 0
  end.

Definition vec_entry (x : Vec2) (j : nat) : R :=
  match j with
  | O => v1 x
  | S O => v2 x
  | _ => 0
  end.

Definition sum2 (f : nat -> R) : R := f O + f (S O).

Definition matvec2 (A : Mat2) (x : Vec2) : Vec2 :=
  mkVec2
    (sum2 (fun j => mat_entry A O j * vec_entry x j))
    (sum2 (fun j => mat_entry A (S O) j * vec_entry x j)).

Definition PiZ (z : State5) : State5 :=
  mkState5 (s_cw z) (s_cpi z) (s_cmu z) (s_ceta z) 0.

Theorem v0036_ngq_step07_kernel_span_projection :
  forall (A : Mat2) (x : Vec2) (z : State5),
    matvec2 A x =
      mkVec2 (m11 A * v1 x + m12 A * v2 x)
             (m21 A * v1 x + m22 A * v2 x)
    /\ PiZ (PiZ z) = PiZ z.
Proof.
  intros A x z.
  split.
  - destruct A as [a b c d].
    destruct x as [u v].
    unfold matvec2, sum2, mat_entry, vec_entry.
    reflexivity.
  - destruct z as [cw cpi cmu ceta F].
    unfold PiZ.
    reflexivity.
Qed.

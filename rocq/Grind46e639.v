Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 590). *)
Lemma NUM78X425 : 558158990 = 558158992 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

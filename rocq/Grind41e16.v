Require Import Arith Lia.

(* NUM73X factored numeral identities (chunk 4). *)
Lemma NUM73X20 : 366492895227 = S (S 366492895225).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

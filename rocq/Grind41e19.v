Require Import Arith Lia.

(* NUM73X factored numeral identities (chunk 7). *)
Lemma NUM73X19 : 366492895226 = S 366492895225.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

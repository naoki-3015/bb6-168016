Require Import Arith Lia.

(* NUM73X factored numeral identities (chunk 6). *)
Lemma NUM73X18 : 366492895226 = 2 * 183246447610 + 6.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Require Import Arith Lia.

(* NUM73X factored numeral identities (chunk 10). *)
Lemma NUM73X17 : 366492895222 = 2 * 183246447610 + 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
